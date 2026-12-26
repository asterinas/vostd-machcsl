import M0.Runtime.Reloc.Cut
import M0.Runtime.Reloc.Cpus
import M0.Runtime.Reloc.IsaBeginResult

/-! The CPU extension loop uses relocated DTB pointers. The final two
mask words and the return to the logging branch are checked against
the same executable blocks as the replay dispatcher. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Feature

def data (img : Image) (dt : File) : Data :=
  { Enter.data dt (roBytes img) with writable := fun k => k < 0x3ee8 }

def initial : Model :=
  ⟨(((Regs.init.set 1 (.lit (KA.extensionInit+0x6c))).set 2 (.lit KernelInit.frameSP)).set
    10 (.lit (KernelInit.frameSP+0x90))).set 11 (.lit KA.deviceTree),
    [⟨0x3cf0,8,.lit 0xfffffffffc2111ad⟩,⟨0x3cf8,8,.lit 0x3ffffffffff⟩]⟩

def start := Cut.freeze KA.cpus initial
def stop := KA.extensionInit+0x6f2

def Final (t : Cut) : Prop :=
  t.pc = stop ∧ t.model.regs.get 2 = .lit KernelInit.frameSP ∧
    t.model.regs.get 3 = .reg 3 ∧
    lookup 0x3cf0 8 t.cells = some (.lit 0x27e5c80011ad) ∧
    lookup 0x3cf8 8 t.cells = some (.lit 0x20250090)

instance (c : Cut) : Decidable (Final c) := by
  unfold Final
  infer_instance

def Verified (img : Image) (dt : File) (n : Nat) : Prop :=
  ∃ t, Cut.advance (data img dt) start n = some t ∧ Final t

variable {e : Env} {m : Memory} {st : Bytes} {s t : State} {dt : File} {img : Image}

theorem entered (h : IsaBegin.Result s t) (eq : e.regs = t.regs) :
    initial.state e st m = Stack.frame t.regs st m := by
  have ra : t.regs.get 1 = KA.extensionInit+0x6c := h.link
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
