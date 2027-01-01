import M0.Runtime.Kspace.Table.Largest.Layout

/-! Trace the alignment assertions and the two unsigned range checks.
Repeated scratch writes never touch the saved return address. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

open PadIntegral (branch literal)

def saved (s : State) (d : Nat) := put (ret d) 8 (s.regs.get 1) s.mem
def clear (m : Memory) (d : Nat) := put (scratch d) 8 0 m
def tested (s : State) (d : Nat) (va n : PAddr) : State :=
  let r := ((s.regs.set 2 (sp d)).set 14 4096).set 14 4095
  let r := ((r.set 15 0).set 15 0).set 14 0
  let r := ((r.set 14 (-1)).set 14 0xffff800000000000).set 14 (n+va)
  ⟨r,clear (clear (clear (saved s d) d) d) d⟩

theorem masked {v : PAddr} (aligned : v.toNat % 4096 = 0) : v &&& 4095 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod v.toNat 12).trans aligned

theorem checked (h : Ready s d o pa va n) :
    Early.run entry s tests imageBank = some (writePC,tested s d va n) := by
  have ptr := h.layout.localSlot
  have ra := h.layout.returnSlot
  have first : Writes s.mem (saved s d) (ret d) 8 := Writes.store _ _ _ _
  have clean (m : Memory) : Writes m (clear m d) (scratch d) 8 := Writes.store _ _ _ _
  have one := first.has (h.space ptr.1.2)
  have two := (clean _).has one
  have three := (clean _).has two
  have aligned : sp d + 0 = sp d := BitVec.add_zero _
  have lower : bcond .BLTU va 0xffff800000000000 = false := by
    change va.ult _ = false
    exact Bool.eq_false_iff.mpr (fun hlt =>
      Nat.not_lt.mpr h.valid.kernel (BitVec.ult_iff_toNat_lt.mp hlt))
  have upper : bcond .BGEU va (n+va) = false := by
    simp [bcond,BitVec.ult_iff_toNat_lt]
    exact h.valid.ordered
  apply Instruction.link (ops := rv_ops% tests) (by kernel_rfl)
  erw [PadIntegral.adjust (sp d) (by
      change s.regs.get 2 + (-16) = _
      rw [h.stack,h.layout.push]),
    Segment.store (op := .sd) (va := sp d + 8) ra.1.1 (h.space ra.1.2) (s.regs.get 1),
    PadIntegral.core 14 4096,Steps.addi 4095 (by exact (show (4096 : PAddr) + (-1) = 4095 by decide +kernel)),
    Segment.mask 0 (by change s.regs.get 11 &&& 4095 = _; rw [h.first,masked h.valid.virtualAligned]),
    Segment.store (op := .sd) (va := sp d) ptr.1.1 one 0 (by exact aligned),
    branch (dest := leavePC) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.mask 0 (by change s.regs.get 12 &&& 4095 = _; rw [h.start,masked h.valid.physicalAligned]),
    Segment.store (op := .sd) (va := sp d) ptr.1.1 two 0 (by exact aligned),
    branch (dest := rv_pc% KA.largestPages [33]) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.mask 0 (by change 4095 &&& s.regs.get 13 = _; rw [h.size,BitVec.and_comm,masked h.valid.multiple]),
    Segment.store (op := .sd) (va := sp d) ptr.1.1 three 0 (by exact aligned),
    branch (dest := rv_pc% KA.largestPages [42]) false (by decide +kernel) (by rfl) (by kernel_rfl),
    literal (-1),Segment.shl 0xffff800000000000 (by exact (show (-1 : PAddr) <<< 47 = 0xffff800000000000 by decide +kernel)),
    branch (dest := rv_pc% KA.largestPages [51]) false (by decide +kernel)
      (by change bcond .BLTU (s.regs.get 11) _ = _; rw [h.first]; exact lower) (by kernel_rfl),
    Segment.add (n+va) (by change s.regs.get 13 + s.regs.get 11 = _; rw [h.size,h.first]),
    branch (dest := rv_pc% KA.largestPages [51]) false (by decide +kernel)
      (by change bcond .BGEU (s.regs.get 11) _ = _; rw [h.first]; exact upper) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.Largest
