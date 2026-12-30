import M0.Runtime.Kspace.Table.DirectMap.Empty.Spec

/-! All four conditional branches take their forward edges. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Empty
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (branch load)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {d : Nat}

def checked (s : State) := (((s.set 10 0).set 10 0).set 10 0).set 10 0

theorem execute (h : Ready s d) :
    Early.run entry s sites imageBank = some (exitPC,checked s) := by
  have addr (i : Nat) : s.regs.get 2 + BitVec.ofNat 64 (48 + 16 * i) = Drop.tag d i := by
    rw [h.stack,Drop.tag,Drop.base,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  apply Instruction.link (ops := rv_ops% sites) (by kernel_rfl)
  erw [load (op := .ld) (x := 0) (h.empty 0 (by decide)) (by exact addr 0),
    branch (dest := second) true (by decide +kernel) (by rfl) (by kernel_rfl),
    load (op := .ld) (x := 0) (h.empty 1 (by decide)) (by exact addr 1),
    branch (dest := third) true (by decide +kernel) (by rfl) (by kernel_rfl),
    load (op := .ld) (x := 0) (h.empty 2 (by decide)) (by exact addr 2),
    branch (dest := fourth) true (by decide +kernel) (by rfl) (by kernel_rfl),
    load (op := .ld) (x := 0) (h.empty 3 (by decide)) (by exact addr 3),
    branch (dest := exitPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem post (s : State) : Post s (checked s) := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [checked,State.set,RegMap.get,RegMap.set,ite_eq_right hk]

end M0.Runtime.Kspace.Table.DirectMap.Empty
