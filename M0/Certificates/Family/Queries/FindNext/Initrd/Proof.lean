import M0.Certificates.Family.Queries.FindNext.Initrd.Spec

/-! Execute the independent initrd suffix and recover the reservation ABI. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Success
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

local instance activeProof : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {m n body fields j : Nat}
  {s : Path} {p : Pattern.Params} {t u : Cut}

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

theorem answer {q : Pattern.ISA.Snapshot} {r : Regs}
    {dest : PAddr} {regs : List (Reg × Addr)} {pos : Nat}
    (post : Reserve.answer dest regs pos (q.cut p) = true)
    (pc : u.pc = q.pc) (gp : r.get 3 = .reg 3)
    (ext : Extends (Substitution.model r (q.state.eval p)) u.model) :
    Reserve.answer dest regs pos u = true := by
  simp only [Reserve.answer,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Pattern.ISA.Snapshot.cut,Cut.thaw] at post ⊢
  obtain ⟨⟨⟨done,values⟩,global⟩,empty⟩ := post
  refine ⟨⟨⟨pc.trans done,List.all_eq_true.mpr ?_⟩,(ext.get global).trans gp⟩,?_⟩
  · intro z mem
    have ok := List.all_eq_true.mp values z mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    exact ⟨ok.1,ext.get ok.2⟩
  have cell := M0.Runtime.Reloc.Family.Substitution.lookup r (of_decide_eq_true empty)
  exact ext.sep.lookupOf (by decide) (ext.sub (member cell))

/-- Both the root and the matched site are checked under the complete
reservation write policy. Recursive calls use the lower scratch area. -/
theorem execute
    (before : Origin site img dt mask (Opening.limit dt) body fields j)
    (code : s.checked = true) (ok : s.accepts img dt mask p body fields j = true) :
    ∃ n u, Family.advance mask (Reserve.initData img dt) Reserve.initStart n = some u ∧
      Reserve.noInitrd u = true := by
  have env : Policy site img dt (Reserve.initData img dt) 0x6d10 false :=
    ⟨scope,rfl,fun _ ok => Bool.or_eq_true_iff.mpr (.inl ok),arguments_independent img dt⟩
  obtain ⟨seen,post⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n,u,_,trace,final,gp,ext⟩ :=
    s.toCall.execute (start:=Reserve.initStart) env (space img dt) before List.Pairwise.nil (by kernel_rfl) code seen
  exact ⟨n,u,trace,answer post final gp ext⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
