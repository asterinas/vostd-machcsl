import M0.Runtime.FrameAllocator.Insertion.Rank
import M0.Runtime.FrameAllocator.Insertion.ReadTag

/-! Combine rank selection, XOR lookup and the dynamic tag read.
The maximal rank and out-of-range buddies bypass the tag read.
Only a real hit needs the non-coalescing premise. -/
namespace M0.Runtime.FrameAllocator.Insertion.Lookup
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def reached (r : Rank.Code) (b : BootConfig) (lo : PAddr) (k : Nat) :=
  k != r.top && Inspect.active b lo k

def approach (r : Rank.Code) (c : Inspect.Code) (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if k = r.top then r.test ++ r.rank else Rank.sites r k ++ Inspect.approach c b lo k

def trace (p : PAddr) (r : Rank.Code) (c : Inspect.Code) (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if reached r b lo k then code (approach r c b lo k) ++ Inspect.inspectRows p c
  else code (approach r c b lo k)

structure Inputs (b : BootConfig) (s : State) (lo base sp : PAddr) (k top : Nat)
    (id owner : PAddr) : Prop extends Rank.Inputs s base k top where
  ptr : s.regs.get 2 = sp
  cursor : s.regs.get 9 = Unused.cursor lo
  size : s.regs.get 19 = Buddy.size k
  aligned : lo.toNat % 4096 = 0
  pub : Track.Published (Track.region b) s.mem
  space : Walk.StackSpace s.mem
  stack : Stack sp
  tag : k ≠ top → Probe.Different b s.mem lo k id
  label : PadIntegral.Read imageBank s.mem (bucketVA base k+24) 8 owner
  above : initRoPA.toNat ≤ (field base k 24).toNat

variable {b : BootConfig} {s : State} {p lo base sp id owner : PAddr} {k : Nat}
    {r : Rank.Code} {c : Inspect.Code}

theorem run (rank : Rank.Linked r) (link : Inspect.Linked p c)
    (locate : r.locate = p+124) (exit : r.exitPC = p+288)
    (h : Inputs b s lo base sp k r.top id owner) :
    ∃ t, Early.run r.start s (approach r c b lo k) imageBank =
        some (if reached r b lo k then p+156 else p+288,t) ∧
      Probe.Keeps s t ∧ Writes s.mem t.mem (physical (dst sp)) 16 ∧
      (reached r b lo k = true → t.regs.get 8 = bucketVA base k ∧
        Slot.Frame b (Buddy.buddyAddr lo k) ∧ Resolve.Found t.mem (dst sp) (Buddy.buddyAddr lo k)) := by
  unfold approach
  by_cases top : k = r.top
  · subst k
    have yes := Rank.maxRun rank h.toInputs
    rw [exit] at yes
    rw [ite_eq_left rfl,show reached r b lo r.top = false by simp [reached]]
    refine ⟨_,yes,?_,.refl _ _ _,by intro hit; contradiction⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [ite_eq_right top,reached,bne_iff_ne.mpr top,Bool.true_and]
  obtain ⟨u,choose,mem,keep,list⟩ := Rank.choose rank h.toInputs top
  rw [locate] at choose
  have inputs : Inspect.Inputs u lo base sp k :=
    ⟨(keep 2 (by decide)).trans h.ptr,(keep 9 (by decide)).trans h.cursor,
      (keep 19 (by decide)).trans h.size,list,Nat.lt_of_lt_of_le h.small rank.bound,h.aligned⟩
  obtain ⟨v,exec,rest,writes,post⟩ := Inspect.run link inputs
    (b := b) (by rw [mem]; exact h.pub) (by rw [mem]; exact h.stack.output h.space)
  rw [mem] at writes
  exact ⟨_,Early.run_chain choose exec,fun j hj => (rest j hj).trans (keep j hj),writes,post⟩

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (plan : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → Claim.Dynamic cpu cfg K (Slot.va x 7) (Slot.pa b x 7))
    (rank : Rank.Linked r) (link : Inspect.Linked p c)
    (locate : r.locate = p+124) (exit : r.exitPC = p+288)
    (h : Inputs b s lo base sp k r.top id owner) :
    ∃ t, Binary.path phys K cpu cfg r.start (s.own cpu) (trace p r c b lo k)
      (Inspect.target p (reached r b lo k) owner) (t.own cpu) ∧
      Inspect.Checked s t base sp k id owner (reached r b lo k) := by
  obtain ⟨t,exec,keep,writes,landed⟩ := run rank link locate exit h
  have path := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  unfold trace
  cases active : reached r b lo k
  · rw [active] at path
    exact ⟨_,path,keep,writes,by intro hit; contradiction⟩
  rw [active] at path
  obtain ⟨list,f,ok⟩ := landed active
  have small : k ≠ r.top := bne_iff_ne.mp (Bool.and_eq_true_iff.mp active).1
  obtain ⟨v,word,diff⟩ := h.tag small f
  have tag := writes.keep word (.inl (Nat.le_trans h.stack.scratch
    (Nat.le_trans (by decide +kernel) (f.afterDataAt plan 7 (by decide)))))
  have label := writes.keep h.label.2 (.inl (Nat.le_trans h.stack.scratch h.above))
  obtain ⟨u,tail,post⟩ := Inspect.hit cpu hc bank access link (dyn f) (t := t)
    ((keep 2 (by decide)).trans h.ptr) ok list ⟨h.label.1,label⟩ ⟨_,tag,diff⟩ keep writes
  exact ⟨_,path.append tail,post⟩

end M0.Runtime.FrameAllocator.Insertion.Lookup
