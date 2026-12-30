import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Kspace.Cache.Borrow

/-! The SD writes the borrow flag before testing the free count.
Only the flag changes. The count therefore still comes from the
incoming state when the callback chooses the refill path. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata.Borrow
open PadIntegral (Read load)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

def result (r : RegMap) :=
  let q := Cache.Borrow.acquired r
  let q := (((q.set 11 0).set 10 4096).set 11 32768).set 19 4096
  (q.set 1 (PcRel.upper (rv_next% refillPC [3]) exitPC)).set 1 returnPC

def claimed (m : Memory) := put borrowPA 8 (-1) m

variable {s : State}

theorem execute (h : Ready s) :
    Early.run entry s sites imageBank = some (exitPC,⟨result s.regs,claimed s.mem⟩) := by
  have empty : Read imageBank (claimed s.mem) countVA 8 0 :=
    ⟨by decide +kernel,other h.empty separate _⟩
  have first := Cache.Borrow.acquire h.cache h.size h.free
  rw [sites,List.append_assoc]
  apply run_chain first
  apply Instruction.link (ops := (rv_ops% count) ++ (rv_ops% refill)) (by kernel_rfl)
  simp only [List.cons_append,List.nil_append]
  erw [load (op := .ld) empty (by
    change s.regs.get 18 + 104 = countVA
    rw [h.cache]; kernel_rfl)]
  kernel_rfl

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t := by
  have w := Writes.store s.mem borrowPA 8 (-1)
  refine ⟨_,execute h,rfl,rfl,rfl,rfl,rfl,h.cache,h.size,rfl,
    same ⟨_,h.free⟩ _,w.keep h.empty separate,w,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f⟩ := hk
  simp only [result,Cache.Borrow.acquired,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e,ite_eq_right f]

end M0.Runtime.Kspace.Cache.Enter
