import M0.Certificates.Family.Queries.FindNext.Cpus.Proof
import M0.Certificates.Family.Mixed.Selected.Link

/-! Compose the ISA continuation with a symbolic caller state.
The register substitution acts on both the saved stack words and the
registers. Immutable loads are required to be independent of it. -/
namespace M0.Runtime.Reloc.Family.Substitution
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

variable (σ : Regs) {e : Env} {bank : RamBank} {m : Memory} {st : Bytes}
  {c q : Cut} {d : Data} {n : Nat}

/-- Reinterpret every symbolic register through its value at the call. -/
private def env (e : Env) : Env := {e with regs := σ.eval e}

private theorem interpret (v : Value) :
    (value σ v).eval e = v.eval (env σ e) := by cases v <;> rfl

private theorem access (stable : Fixed σ d) (a : Access e d bank m) :
    Access (env σ e) d bank m := by
  refine ⟨?_,a.inside,a.text,a.ro⟩
  intro bs addr op x h
  obtain ⟨legal,v,read,eq⟩ := a.extra bs addr op x h
  refine ⟨legal,v,read,?_⟩
  rw [←interpret,stable _ _ _ h,eq]

private theorem state :
    (cut σ c).model.state e st m = c.model.state (env σ e) st m := by
  have reg : (regs σ c.model.regs).eval e = c.model.regs.eval (env σ e) :=
    funext fun i => interpret σ (c.model.regs i)
  rw [cut,Cut.thaw,Model.state,Model.state,model,reg]

private theorem stack :
    Match e st (cut σ c).cells ↔ Match (env σ e) st c.cells := by
  simp only [Match,cut,Cut.freeze,model,Cut.model,List.forall_mem_map,Cell.agrees,cell,interpret]

theorem path (stable : Fixed σ d) (run : Feature.Path d c q n) :
    Feature.Path d (cut σ c) (cut σ q) n := by
  intro e bank m st a mem
  obtain ⟨u,hit,out,allowed⟩ := run (access σ stable a) ((stack σ).mp mem)
  exact ⟨u,by rw [state,state]; exact hit,(stack σ).mpr out,allowed⟩

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

theorem result {masks : Feature.Masks} (gp : σ.get 3 = .reg 3)
    (post : Feature.FinalFor masks q) :
    Feature.FinalFor masks (cut σ q) := by
  obtain ⟨pc,stack,global,low,high⟩ := post
  refine ⟨pc,?_,?_,M0.Runtime.Reloc.Family.Substitution.lookup σ low,
    M0.Runtime.Reloc.Family.Substitution.lookup σ high⟩
  · rw [cut,Cut.thaw,model,get,stack]; rfl
  rw [cut,Cut.thaw,model,get,global]; exact gp

end M0.Runtime.Reloc.Family.Substitution
