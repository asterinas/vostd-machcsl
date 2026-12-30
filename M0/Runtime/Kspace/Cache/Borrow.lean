import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Kspace.Cache.Batch.Code
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Shared instruction sequences before the empty test and after
a page has been selected. Neither step assumes anything about slot
contents or about the value of the allocator counter. -/
namespace M0.Runtime.Kspace.Cache.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read core load branch)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def acquired (r : RegMap) := ((((r.set 10 0).set 10 1).set 12 (-1)).set 13 2).set 12 1
def released (r : RegMap) := (((r.set 10 1).set 12 (-1)).set 12 0).set 12 1

theorem acquire {s : State} (cache : s.regs.get 18 = Next.cacheSlot)
    (size : s.regs.get 8 = 4096) (free : Word s.mem Enter.borrowPA 8 0) :
    Early.run Enter.entry s Enter.borrow imageBank =
      some (Enter.countPC,⟨acquired s.regs,put Enter.borrowPA 8 (-1) s.mem⟩) := by
  have old : Read imageBank s.mem Enter.borrowVA 8 0 := ⟨by decide +kernel,free⟩
  let r := (s.regs.set 18 Next.cacheSlot).set 8 4096
  have path : Early.run Enter.entry ⟨r,s.mem⟩ Enter.borrow imageBank =
      some (Enter.countPC,⟨acquired r,put Enter.borrowPA 8 (-1) s.mem⟩) := by
    apply Instruction.link (ops := rv_ops% Enter.borrow) (by kernel_rfl)
    dsimp only [r]
    erw [load (op := .ld) old (by kernel_rfl),
      branch (dest := (rv_pc% KA.frameAlloc [225])) false (by decide +kernel)
        (by kernel_rfl) (by kernel_rfl),
      core 10 1,core 12 (-1),core 13 2,
      Segment.store (op := .sd) (va := Enter.borrowVA) old.1 ⟨_,free⟩ (-1) (by kernel_rfl),
      branch (dest := (rv_pc% KA.frameAlloc [49])) false (by decide +kernel)
        (by kernel_rfl) (by kernel_rfl),
      core 12 1,
      branch (dest := Enter.countPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
    rfl
  dsimp only [r] at path
  rw [set_known _ _ _ cache,set_known _ _ _ size] at path
  exact path

theorem release {r : RegMap} {m : Memory} {base : PAddr} (cache : r.get 18 = base)
    (old : Read imageBank m base 8 (-1)) :
    Early.run Batch.hitPC ⟨r,m⟩ Batch.success imageBank =
      some (Batch.chargePC,⟨released r,put (physical base) 8 0 m⟩) := by
  apply Instruction.link (ops := rv_ops% Batch.success) (by kernel_rfl)
  erw [core 10 1,load (op := .ld) old (by change r.get 18 + 0#64 = base; rw [BitVec.add_zero,cache]),
    core 12 0,Segment.store (op := .sd) old.1 ⟨_,old.2⟩ 0
      (by change r.get 18 + 0#64 = base; rw [BitVec.add_zero,cache]),core 12 1,
    branch (dest := Batch.checkPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Cache.Borrow
