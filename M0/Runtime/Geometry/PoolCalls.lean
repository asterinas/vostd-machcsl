import M0.Runtime.Allocation.Issue
import M0.Runtime.Geometry.PoolSequence

/-! Compose early_alloc calls with the two-pool ownership invariant.
Each invocation starts with the preceding return state, changing only
a0 (alignment) and a1 (byte count). The traces cover the allocator
from its entry to its return. They omit caller-side instructions
between calls. A single valid spill slot is reused across the entire
sequence. The default frame is the AP caller. -/

namespace M0.Runtime.Allocation.Batch
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize Pools

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

/-- The low pool ends at or below 4 GiB. A byte count representable
as a positive signed RV64 word cannot overflow that low addition. -/
def Bounded (n : Nat) := Cursors.Pages n ∧ n < 2^63

def prepare (s : State) (n : Nat) : State :=
  ⟨args s.regs (BitVec.ofNat 64 n),s.mem⟩

structure Ready (b : BootConfig) (pre : State) (s : Cursors) (f : CallFrame := apFrame) : Prop where
  fields : Fields b pre.mem s.low.tail 0 s.high.tail f
  stack : pre.regs.get 2 = f.sp
  low : 4096 ≤ s.low.tail.toNat
  loEnd : s.low.limit = lowEnd (layoutFor b)
  hiEnd : s.high.limit = highEnd (layoutFor b)

/-- The intermediate memory and registers are the actual returned
state. The same list of events indexes both the executable cursor
model and the RISC-V return values. -/
inductive Calls (b : BootConfig) :
    State → Cursors → List Cursors.Event → State → Cursors → Nat → (f : CallFrame := apFrame) → Prop
  | nil {pre s f} : Calls b pre s [] pre s 0 f
  | cons {pre mid out : State} {s u : Cursors} {n k total : Nat} {es} {f : CallFrame}
      (request : Bounded n) (lower : 13 ≤ k) (upper : k ≤ 16)
      (run : program.run b.ram KA.earlyAlloc (prepare pre n) k =
        some (jumpPc (pre.regs.get 1),mid))
      (reply : Reply (prepare pre n).regs mid.regs (s.step n).1)
      (writes : WritesFor pre.mem mid.mem (pre.regs.get 1) s.low.tail s.high.tail
        (BitVec.ofNat 64 n) (s.step n).1 f)
      (fields : Fields b mid.mem (s.step n).2.low.tail 0 (s.step n).2.high.tail f)
      (rest : Calls b mid (s.step n).2 es out u total f) :
      Calls b pre s (⟨(s.step n).1,n⟩ :: es) out u (k + total) f

variable {b : BootConfig} {f : CallFrame} {s u : Cursors} {pool : FreeRAM} {bank : RamBank}
    {pre mid out : State} {n k : Nat} {es : List Cursors.Event}

def Saved (r t : RegMap) :=
  t.get 1 = r.get 1 ∧ t.get 2 = r.get 2 ∧ t.get 3 = r.get 3 ∧
    ∀ i : BitVec 5, i.toNat = 8 ∨ i.toNat = 9 ∨ 18 ≤ i.toNat → t.get i = r.get i

private theorem saved {a : Option PAddr} (h : Reply (prepare pre n).regs mid.regs a) :
    Saved pre.regs mid.regs := by
  have keep : Saved pre.regs (prepare pre n).regs := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i hi
    have neq (j : BitVec 5) (hj : 10 ≤ j.toNat ∧ j.toNat < 18) : i ≠ j := by
      intro eq
      rw [eq] at hi
      omega
    simp only [prepare,args,RegMap.get,RegMap.set,ite_eq_right (neq 10 (by decide)),
      ite_eq_right (neq 11 (by decide))]
  cases a with
  | none =>
    exact ⟨h.1,h.2.1,h.2.2.1,fun i hi => (h.2.2.2.1 i hi).trans (keep.2.2.2 i hi)⟩
  | some a =>
    change Returns _ _ a at h
    exact ⟨h.link,h.stack,h.gp,fun i hi => (h.saved i hi).trans (keep.2.2.2 i hi)⟩

theorem Calls.summary (h : Calls b pre s es out u k f) :
    13 * es.length ≤ k ∧ k ≤ 16 * es.length ∧ Saved pre.regs out.regs := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl,rfl,rfl,fun _ _ => rfl⟩
  | cons _ lo hi _ reply _ _ _ ih =>
    obtain ⟨short,long,keep⟩ := ih
    have first := saved reply
    rw [List.length_cons]
    exact ⟨by omega,by omega,keep.1.trans first.1,keep.2.1.trans first.2.1,
      keep.2.2.1.trans first.2.2.1,fun i ok => (keep.2.2.2 i ok).trans (first.2.2.2 i ok)⟩

private theorem wrote {addr : Option PAddr} {m t : Memory} {ra lo hi size : PAddr}
    (fields : Fields b m lo 0 hi f) (writes : WritesFor m t ra lo hi size addr f) :
    Report.Word t f.slot 8 ra := by
  have spill := Fallback.savedLocked fields ra
  cases addr with
  | none =>
    change t = Fallback.failedMem f m ra at writes
    rw [writes]
    exact other spill (f.after _ _) _
  | some a =>
    rcases writes with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact Allocation.saved fields _ _
    exact other (other spill (f.after _ _) _) (f.after _ _) _

/-- Every call writes the same return PC into this frame's spill slot,
including when the last request failed. -/
theorem Calls.spill (h : Calls b pre s es out u k f)
    (initial : Fields b pre.mem s.low.tail 0 s.high.tail f) (nonempty : es ≠ []) :
    Report.Word out.mem f.slot 8 (pre.regs.get 1) := by
  induction h with
  | nil => contradiction
  | @cons pre mid out s u n k total es f _ _ _ _ reply writes fields rest ih =>
    by_cases last : es = []
    · subst es
      cases rest
      exact wrote initial writes
    rw [← (saved reply).1]
    exact ih fields last

/-- The only possible stores are the stack spill, the lock word and
the two bump pointers. -/
def Outside (f : CallFrame) (a : PAddr) (n : Nat) : Prop :=
  apart f.slot 8 a n ∧ apart Report.alloc 4 a n ∧
  apart bump 8 a n ∧ apart (Report.alloc + 0x38) 8 a n

private theorem keep {addr : Option PAddr} {m t : Memory} {ra lo hi size a : PAddr}
    {value : BitVec (8*n)} (writes : WritesFor m t ra lo hi size addr f)
    (sep : Outside f a n) (word : Report.Word m a n value) : Report.Word t a n value := by
  obtain ⟨slot,lock,low,high⟩ := sep
  have byte : apart Report.alloc 1 a n := by unfold apart at lock ⊢; omega
  have acquired : Report.Word (locked m ra f) a n value := other (other word slot _) lock _
  cases addr with
  | none =>
    change t = Fallback.failedMem f m ra at writes
    rw [writes]
    exact other acquired byte _
  | some _ =>
    rcases writes with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact other (other acquired low _) byte _
    exact other (other acquired high _) byte _

theorem Calls.preserve (h : Calls b pre s es out u k f) {a : PAddr} {value : BitVec (8*n)}
    (sep : Outside f a n) (word : Report.Word pre.mem a n value) :
    Report.Word out.mem a n value := by
  induction h with
  | nil => exact word
  | cons _ _ _ _ _ writes _ _ ih => exact ih sep (keep writes sep word)

theorem Ready.invoke (h : Ready b pre s f) (image : imageBank.Within b.ram)
    (v : s.Valid pool bank) (req : Bounded n) :
    Call b (prepare pre n).regs pre.mem s.low.tail s.high.tail (BitVec.ofNat 64 n) (s.step n) f := by
  have bound : s.low.tail.toNat ≤ 2^32 := by
    have le := v.low.ordered
    rw [h.loEnd,lowEnd_eq] at le
    exact Nat.le_trans le (Nat.min_le_right ..)
  have small := req.2
  have size : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have page : s.high.tail.toNat % 4096 = 0 := by
    rcases v.high with empty | active
    · rw [empty.1]; rfl
    exact active.2.aligned
  have arg : PageArgs s.low.tail (BitVec.ofNat 64 n) := by
    refine ⟨v.low.aligned,?_,?_,?_⟩ <;> rw [size]
    · exact req.1.1
    · exact req.1.2
    omega
  have fixed : Cursors.ofTails b s.low.tail s.high.tail = s := by
    rw [Cursors.ofTails,← h.loEnd,← h.hiEnd]
  have call := allocateAtFrame (r := (prepare pre n).regs) image h.low arg page h.fields h.stack rfl rfl
  rw [fixed,size] at call
  exact call

theorem execute (image : imageBank.Within b.ram)
    (ns : List Nat) (bounded : ∀ n ∈ ns, Bounded n) (v : s.Valid pool bank) (h : Ready b pre s f) :
    let result := s.run ns
    ∃ out k, Calls b pre s result.1 out result.2 k f ∧ Ready b out result.2 f := by
  induction ns generalizing pre s pool with
  | nil => exact ⟨pre,0,.nil,h⟩
  | cons n ns ih =>
    have req := bounded n (by simp)
    obtain ⟨k,mid,lo,hi,run,reply,writes,fields⟩ := h.invoke image v req
    obtain ⟨_,valid,progress⟩ := v.step req.1
    have again : Ready b mid (s.step n).2 f :=
      ⟨fields,(saved reply).2.1.trans h.stack,Nat.le_trans h.low progress.low,
        progress.lowEnd.trans h.loEnd,progress.highEnd.trans h.hiEnd⟩
    obtain ⟨out,total,tail,last⟩ := ih (fun _ mem => bounded _ (List.mem_cons_of_mem _ mem))
      valid again
    exact ⟨out,k+total,.cons req lo hi run reply writes fields tail,last⟩

/-- One execution and one physical ownership proof, indexed by exactly
the same event addresses, byte lengths and final cursor pair. -/
structure Result (b : BootConfig) (pre : State) (s : Cursors) (ns : List Nat)
    (pool : FreeRAM) (bank : RamBank) (f : CallFrame := apFrame) : Prop where
  returned : ∃ out k, Calls b pre s (s.run ns).1 out (s.run ns).2 k f ∧
    Ready b out (s.run ns).2 f ∧ 13 * ns.length ≤ k ∧ k ≤ 16 * ns.length ∧ Saved pre.regs out.regs
  requests : (s.run ns).1.map Cursors.Event.size = ns
  chain : Cursors.Chain bank pool (s.run ns).1
  valid : (s.run ns).2.Valid (Cursors.residual pool (s.run ns).1) bank
  progress : Cursors.Progress s (s.run ns).2 ((s.run ns).1.map Cursors.Event.bytes).sum

theorem verify (image : imageBank.Within b.ram)
    (ns : List Nat) (bounded : ∀ n ∈ ns, Bounded n) (v : s.Valid pool bank) (h : Ready b pre s f) :
    Result b pre s ns pool bank f := by
  obtain ⟨out,k,calls,last⟩ := execute image ns bounded v h
  obtain ⟨sizes,chain,valid,progress⟩ := v.run ns (fun n mem => (bounded n mem).1)
  have count := congrArg List.length sizes
  rw [List.length_map] at count
  have summary := calls.summary
  rw [count] at summary
  exact ⟨⟨out,k,calls,last,summary⟩,sizes,chain,valid,progress⟩

end M0.Runtime.Allocation.Batch

namespace M0.Runtime.Input
open MachCSL M0.Early M0.Regions.Normalize Pools Geometry Allocation

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

/-- Start from the allocator fields after the descriptor reservation.
The physical bank and memory resources come from this DTB input. -/
theorem issueSequenceAt (h : Suitable i.config) {pre : State} {f : CallFrame}
    (fields : Fields i.config pre.mem (remainingLow i.config).tail 0 (remainingHigh i.config).tail f)
    (sp : pre.regs.get 2 = f.sp) (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    Batch.Result i.config pre (Cursors.afterMetadata i.config) ns i.afterDescriptors machine.ram f := by
  have image := (fromInput i (i.validLayout h) (h.room i.supported.valid)).image
  have valid := i.afterValid h
  apply Batch.verify image ns bounded valid
  refine ⟨fields,sp,Nat.le_trans (Nat.le_trans (show 4096 ≤ devBound by decide)
    platform.compatible.aboveDevices) valid.low.lower,?_,?_⟩
  · change (remainingLow i.config).limit = _
    unfold remainingLow
    split <;> rfl
  change (remainingHigh i.config).limit = _
  unfold remainingHigh
  split <;> rfl

/-- The AP caller remains available as a specialization. -/
theorem issueSequence (h : Suitable i.config) {pre : State}
    (fields : Fields i.config pre.mem (remainingLow i.config).tail 0 (remainingHigh i.config).tail)
    (sp : pre.regs.get 2 = callerSP) (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    Batch.Result i.config pre (Cursors.afterMetadata i.config) ns i.afterDescriptors machine.ram :=
  i.issueSequenceAt (f := apFrame) h fields sp ns bounded

end M0.Runtime.Input
