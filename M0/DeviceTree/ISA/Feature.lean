import M0.Runtime.Reloc.Cut
import M0.DeviceTree.CPU.Cpus
import M0.DeviceTree.ISA.IsaBeginResult

/-! The CPU extension loop uses relocated DTB pointers. The final two
mask words and the return to the logging branch are checked against
the same executable blocks as the replay dispatcher. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Feature

/-- When neither ISA property exists the generated code checks the
logger threshold. This byte is still zero before logger setup. -/
def featureExtra (dt : File) (a : PAddr) : Load → Option Value
  | .lb => if a = KA.logLevel then some (.lit 0) else none
  | op => Enter.extra dt a op

def data (img : Image) (dt : File) : Data :=
  { Enter.data dt (roBytes img) with writable := fun k => k < 0x3ee8, extra := featureExtra dt }

def initial : Model :=
  ⟨(((Regs.init.set 1 (.lit (rv_pc% KA.extensionInit [30]))).set 2 (.lit KernelInit.frameSP)).set
    10 (.lit (KernelInit.frameSP+0x90))).set 11 (.lit KA.deviceTree),
    [⟨0x3cf0,8,.lit 0xfffffffffc2111ad⟩,⟨0x3cf8,8,.lit 0x3ffffffffff⟩]⟩

def start := Cut.freeze KA.cpus initial
def stop := rv_pc% KA.extensionInit [610]

/-- The two words are the exact values computed by the linked extension
loop. In particular the high word is later read by the PTE encoder. -/
structure Masks where
  low : PAddr
  high : PAddr
  deriving DecidableEq

def Masks.reference : Masks := ⟨KernelInit.Isa.low,KernelInit.Isa.high⟩

def FinalFor (masks : Masks) (t : Cut) : Prop :=
  t.pc = stop ∧ t.model.regs.get 2 = .lit KernelInit.frameSP ∧
    t.model.regs.get 3 = .reg 3 ∧
    lookup 0x3cf0 8 t.cells = some (.lit masks.low) ∧
    lookup 0x3cf8 8 t.cells = some (.lit masks.high)

instance (masks : Masks) (c : Cut) : Decidable (FinalFor masks c) := by
  unfold FinalFor
  infer_instance

/-- The canonical templates still require both original mask words. -/
abbrev Final := FinalFor Masks.reference

/-- A segment in the actual linked dispatcher. Stack facts at a join
can be forgotten, while the write footprint remains explicit. -/
def Path (d : Data) (c t : Cut) (n : Nat) : Prop :=
  ∀ {e : Env} {bank : RamBank} {m : Memory} {st : Bytes},
    Access e d bank m → Match e st c.cells →
    ∃ u, program.run bank c.pc (c.model.state e st m) n = some (t.pc,t.model.state e u m) ∧
      Match e u t.cells ∧ Allows d st u

namespace Path

variable {d : Data} {c t u : Cut} {n k : Nat}

theorem ofAdvance (step : Cut.advance d c n = some t) : Path d c t n :=
  fun acc mem => run_eq acc mem (Cut.correct step)

theorem trans (a : Path d c t n) (b : Path d t u k) : Path d c u (n+k) := by
  intro e bank m st acc mem
  obtain ⟨_,first,mid,left⟩ := a acc mem
  obtain ⟨_,last,out,right⟩ := b acc mid
  exact ⟨_,Replay.Program.chain first last,out,left.trans right⟩

theorem weaken (pc : c.pc = t.pc) (regs : c.regs = t.regs)
    (sub : ∀ x ∈ t.cells, x ∈ c.cells) : Path d c t 0 := by
  intro e bank m st acc mem
  refine ⟨st,?_,fun x hx => mem x (sub x hx),Allows.refl d st⟩
  simp only [Replay.Program.run,Model.state,Cut.model,pc,regs]

end Path

def Verified (img : Image) (dt : File) (n : Nat) (masks : Masks := .reference) : Prop :=
  ∃ t, Path (data img dt) start t n ∧ FinalFor masks t

theorem verifiedOfTrace {masks : Masks} {img : Image} {dt : File} {n : Nat}
    (trace : ∃ t, Cut.advance (data img dt) start n = some t ∧ FinalFor masks t) :
    Verified img dt n masks := by
  obtain ⟨t,run,post⟩ := trace
  exact ⟨t,Path.ofAdvance run,post⟩

variable {e : Env} {m : Memory} {st : Bytes} {s t : State} {dt : File} {img : Image}

theorem entered (h : IsaBegin.Result s t) (eq : e.regs = t.regs) :
    initial.state e st m = Stack.frame t.regs st m := by
  have ra : t.regs.get 1 = (rv_pc% KA.extensionInit [30]) := h.link
  have ptr : t.regs.get 2 = KernelInit.frameSP := h.stack
  have out : t.regs.get 10 = KernelInit.frameSP+0x90 := h.out
  have tree : t.regs.get 11 = KA.deviceTree := h.tree
  simp only [initial,Model.state,Regs.eval_set,Value.eval]
  change Stack.frame ((((e.regs.set 1 _).set 2 _).set 10 _).set 11 _) st m = _
  rw [eq,set_known _ _ _ ra,set_known _ _ _ ptr,set_known _ _ _ out,set_known _ _ _ tree]

abbrev stack (st : Bytes) := Span.mk initStackPA initStackSize st

theorem stackWord {pos : Nat} {v : PAddr} (fits : pos+8 ≤ initStackSize)
    (place : initStackPA.toNat+pos < 2^64) :
    Report.Word (stack st :: m) (initStackPA+BitVec.ofNat 64 pos) 8 v ↔ read st pos 8 = v := by
  have atPos : (initStackPA+BitVec.ofNat 64 pos).toNat = initStackPA.toNat+pos := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show pos < 2^64 by omega),
      Nat.mod_eq_of_lt place]
  have hit : (stack st).covers (initStackPA+BitVec.ofNat 64 pos) 8 = true := by
    simp only [Span.covers,atPos,decide_eq_true_eq,Bool.and_eq_true]
    omega
  rw [Allocation.head_word hit]
  simp only [Span.read,Span.offset,atPos,Nat.add_sub_cancel_left]

theorem stackInit (low : Report.Word (stack st :: m) (initStackPA+0x3cf0) 8 0xfffffffffc2111ad)
    (high : Report.Word (stack st :: m) (initStackPA+0x3cf8) 8 0x3ffffffffff) :
    Match e st initial.cells := by
  intro c hc
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl <;> simp only [Cell.agrees,trunc8,Value.eval]
  · exact (stackWord (pos := 0x3cf0) (by decide +kernel) (by decide +kernel)).mp low
  exact (stackWord (pos := 0x3cf8) (by decide +kernel) (by decide +kernel)).mp high

theorem outside {u : Bytes} {a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (h : Allows (data img dt) st u) (w : Report.Word (stack st :: m) a n v)
    (above : initStackPA.toNat + 0x3ee8 ≤ a.toNat) :
    Report.Word (stack u :: m) a n v := by
  by_cases hit : (stack st).covers a n = true
  · rw [Allocation.head_word (s := stack u) hit]
    refine Eq.trans ?_ ((Allocation.head_word (s := stack st) hit).mp w)
    apply Allocation.read_ext
    intro j _
    apply h
    change decide (a.toNat - initStackPA.toNat + j < 0x3ee8) = false
    exact decide_eq_false (by omega)
  exact (Allocation.cons_word (s := stack u) hit).mpr
    ((Allocation.cons_word (s := stack st) hit).mp w)

end Feature

end M0.Runtime.Reloc
