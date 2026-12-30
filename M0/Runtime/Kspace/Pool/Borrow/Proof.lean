import M0.Code.Project
import M0.Runtime.Kspace.Pool.Borrow.Spec
import M0.Runtime.Metadata.Steps

/-! The LD observes the unborrowed state. The SD acquires the pool
before the SB records the tag. Eight pages leave seven after subtracting
the nonzero indicator, so execution falls through to the order calculation. -/
namespace M0.Runtime.Kspace.Pool.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata.Borrow
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def ops : List Instruction := rv_ops% sites

private def result (r : RegMap) :=
  let q := ((r.set 11 0).set 11 (-1)).set 12 8
  let q := ((q.set 11 2).set 13 1).set 13 7
  (q.set 11 64).set 12 64

private def claimed (base : PAddr) (m : Memory) := put (physical (base + 8)) 1 2 (put borrowPA 8 (-1) m)

variable {s : State} {base : PAddr}

private theorem execute (h : Ready s base) (ok : legal (base + 8) 1 imageBank = true) :
    Early.run entry s sites imageBank = some (exitPC,⟨result s.regs,claimed base s.mem⟩) := by
  have free : Read imageBank s.mem KA.localPool 8 0 := ⟨by decide +kernel,h.free⟩
  have tag := h.tag.put borrowPA 8 (-1)
  let r := ((s.regs.set 2 base).set 8 32768).set 21 KA.localPool
  have path : Early.run entry ⟨r,s.mem⟩ sites imageBank =
      some (exitPC,⟨result r,claimed base s.mem⟩) := by
    apply Instruction.link (ops := ops) (by kernel_rfl)
    dsimp only [r,ops]
    erw [load (op := .ld) free (by kernel_rfl),
      branch (dest := rv_pc% KA.poolAlloc [221]) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 11 (-1),core 12 8,
      Segment.store (op := .sd) (va := KA.localPool) free.1 ⟨_,h.free⟩ (-1) (by kernel_rfl),
      core 11 2,Metadata.Steps.alu 1,
      Segment.store (op := .sb) (va := base + 8) ok tag 2 (by kernel_rfl),
      core 13 7,core 11 64,core 12 64,
      branch (dest := rv_pc% KA.poolAlloc [70]) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
    kernel_rfl
  dsimp only [r] at path
  rw [set_known _ _ _ h.sp,set_known _ _ _ h.size,set_known _ _ _ h.pool] at path
  exact path

theorem runAt (h : Ready s base) (ok : legal (base + 8) 1 imageBank = true)
    (sep : apart (physical (base + 8)) 1 borrowPA 8) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t base := by
  have borrow := Writes.store s.mem borrowPA 8 (-1)
  have stamp := Writes.store (put borrowPA 8 (-1) s.mem) (physical (base + 8)) 1 2
  refine ⟨_,execute h ok,h.sp,h.size,h.pool,rfl,rfl,rfl,rfl,rfl,
    stamp.keep (same ⟨_,h.free⟩ _) sep,same (borrow.has h.tag) _,?_,
    borrow.toShape.trans stamp.toShape,⟨_,borrow,stamp⟩,fun word hb ht => stamp.keep (borrow.keep word hb) ht⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c⟩ := hk
  simp only [result,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c]

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t :=
  runAt h (by decide +kernel) (by decide +kernel)

end M0.Runtime.Kspace.Pool.Borrow
