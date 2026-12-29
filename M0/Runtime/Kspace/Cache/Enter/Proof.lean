import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! The SD writes the borrow flag before testing the free count.
Only the flag changes. The count therefore still comes from the
incoming state when the callback chooses the refill path. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata.Borrow
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

def result (r : RegMap) :=
  let q := ((((r.set 10 0).set 10 1).set 12 (-1)).set 13 2).set 12 1
  let q := (((q.set 11 0).set 10 4096).set 11 32768).set 19 4096
  (q.set 1 (PcRel.upper (rv_next% refillPC [3]) exitPC)).set 1 returnPC

def claimed (m : Memory) := put borrowPA 8 (-1) m

def ops : List Instruction := rv_ops% sites

variable {s : State}

theorem execute (h : Ready s) :
    Early.run entry s sites imageBank = some (exitPC,⟨result s.regs,claimed s.mem⟩) := by
  have free : Read imageBank s.mem borrowVA 8 0 := ⟨by decide +kernel,h.free⟩
  have empty : Read imageBank (claimed s.mem) countVA 8 0 :=
    ⟨by decide +kernel,other h.empty separate _⟩
  let r := (s.regs.set 18 Next.cacheSlot).set 8 4096
  have path : Early.run entry ⟨r,s.mem⟩ sites imageBank =
      some (exitPC,⟨result r,claimed s.mem⟩) := by
    apply Instruction.link (ops := ops) (by kernel_rfl)
    dsimp only [r,ops]
    erw [load (op := .ld) free (by kernel_rfl),
      branch (dest := (rv_next% entry [197])) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 10 1,core 12 (-1),core 13 2,
      Segment.store (op := .sd) (va := borrowVA) free.1 ⟨_,h.free⟩ (-1) (by kernel_rfl),
      branch (dest := (rv_next% entry [21])) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 12 1,
      branch (dest := countPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      load (op := .ld) empty (by kernel_rfl)]
    kernel_rfl
  dsimp only [r] at path
  rw [set_known _ _ _ h.cache,set_known _ _ _ h.size] at path
  exact path

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t := by
  have w := Writes.store s.mem borrowPA 8 (-1)
  refine ⟨_,execute h,rfl,rfl,rfl,rfl,rfl,h.cache,h.size,rfl,
    same ⟨_,h.free⟩ _,w.keep h.empty separate,w,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f⟩ := hk
  simp only [result,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e,ite_eq_right f]

end M0.Runtime.Kspace.Cache.Enter
