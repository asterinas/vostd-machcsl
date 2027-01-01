import M0.Certificates.Family.Queries.SkipFeature.Spec

/-! Substitute the callee's actual scratch registers. Words selected
from the caller's frame contain no free register variables. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {a : Site} {img : Image} {src dt : File} {c t : Cut} {q : Model}
  {j limit stop depth n : Nat}

private theorem plain_value {x : Value} (h : plain x = true) (σ : Regs) :
    Substitution.value σ x = x := by
  cases x <;> first | rfl | contradiction


structure Kept (c : Cut) (q : Model) : Prop where
  ra : q.regs.get 1 = c.model.regs.get 1
  sp : q.regs.get 2 = c.model.regs.get 2
  s0 : q.regs.get 8 = c.model.regs.get 8
  s1 : q.regs.get 9 = c.model.regs.get 9
  s2 : q.regs.get 18 = c.model.regs.get 18
  s3 : q.regs.get 19 = c.model.regs.get 19
  high : High c.model.regs q.regs

private theorem Kept.same (out : Kept c q) (i : Reg) (h : preserved i = true) :
    q.regs i = c.model.regs i := by
  have cases' : ∀ k : Reg, preserved k = true →
      k = 1 ∨ k = 2 ∨ k = 8 ∨ k = 9 ∨ k = 18 ∨ k = 19 ∨ (20 ≤ k.toNat ∧ k.toNat ≤ 27) := by
    decide +kernel
  rcases cases' i h with rfl|rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩
  · exact out.ra
  · exact out.sp
  · exact out.s0
  · exact out.s1
  · exact out.s2
  · exact out.s3
  have result := out.high.preserved lo hi
  have nz : i ≠ 0#5 := by rintro rfl; contradiction
  simpa only [Regs.get,ite_eq_right nz] using result

private theorem registers (out : Kept c q)
    (call : ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true) :
    Substitution.regs q.regs (fun i => if preserved i then c.model.regs i else .reg i) = q.regs := by
  funext i
  simp only [Substitution.regs]
  split
  · rename_i stable
    have ground := call i stable
    exact (plain_value ground q.regs).trans (out.same i stable).symm
  rfl

private theorem cells {r : Region} (σ : Regs) (cs : Cells) :
    (cs.filter r.stable).map (Substitution.cell σ) = cs.filter r.stable := by
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro x hx
  have stable := (List.mem_filter.mp hx).2
  have ground := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp stable).1).1
  rw [Substitution.cell,plain_value ground]
  rfl

theorem Region.specialize {r : Region} {words : Cells} {pc : PAddr} (out : Kept c q)
    (call : ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true)
    (fixed : words.map (Substitution.cell q.regs) = words) :
    Substitution.cut q.regs (r.target c pc words) =
      Cut.freeze pc ⟨q.regs,words ++ c.cells.filter r.stable⟩ := by
  rw [Substitution.cut,Region.target,Cut.thaw]
  simp only [Substitution.model,List.map_append,cells,registers out call,fixed]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature
