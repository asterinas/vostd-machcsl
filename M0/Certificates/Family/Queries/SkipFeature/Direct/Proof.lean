import M0.Certificates.Family.Queries.SkipFeature.Direct.Spec

/-! Every action uses an already checked call, a direct parser run or
a checked scan applied at the actual input. The action sequence can
contain any number of CPU visits and any mix of the three cases. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
open MachCSL M0.Early M0.Mapped Feature Feature.Mixed

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {img : Image} {src : File} {book : List Scan} {fuel : Nat} {c t : Cut}
    {work : Work} {op : Action} {ops : List Action}

theorem Action.sound (ro : SkipReturn.MaskLiteral (data img src))
    (code : book.all Scan.checked = true) (hit : op.eval img src book fuel c = some (work,t)) :
    ∃ n, Segment img src c t n := by
  cases op with
  | batch phases =>
    obtain ⟨q,path,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact sequence_sound (Phase.sound ro) path
  | parse =>
    obtain ⟨⟨cost,q⟩,path,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨_,_,_,body⟩ := verified ro path
    exact ⟨_,body⟩
  | cached index =>
    rw [Action.eval] at hit
    obtain ⟨s,found,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨q,applied,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    refine ⟨s.count,?_⟩
    intro actual agree
    have ok := List.all_eq_true.mp code s (List.mem_of_getElem? found)
    have path : Path (data img actual) c t s.count := unframe (Scan.path agree ok applied)
    obtain ⟨r,id,gp⟩ := Segment.refl img src t agree
    exact ⟨r,Path.trans path id,gp⟩

theorem executed (ro : SkipReturn.MaskLiteral (data img src))
    (code : book.all Scan.checked = true)
    (hit : execute img src book fuel c ops = some (work,t)) :
    ∃ n, Segment img src c t n := by
  induction ops generalizing c work with
  | nil =>
    cases hit
    exact ⟨_,Segment.refl _ _ _⟩
  | cons op ops ih =>
    rw [execute] at hit
    obtain ⟨⟨cost,q⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨tail,u⟩,last,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨_,head⟩ := Action.sound ro code first
    obtain ⟨_,rest⟩ := ih last
    exact ⟨_,Segment.trans head rest⟩

theorem Schedule.selected {p : Schedule} (ro : SkipReturn.MaskLiteral (data img src))
    (entry : ∃ n, FindNext.Cpus.ISA.Prefix img src c n)
    (ok : p.Valid img src fuel c work) : ∃ n, FeatureProof img src n p.masks := by
  obtain ⟨code,hit⟩ := ok
  unfold Schedule.measure at hit
  obtain ⟨⟨cost,q⟩,run,hit⟩ := Option.bind_eq_some_iff.mp hit
  change (if FinalFor p.masks q then some cost else none) = some work at hit
  split at hit <;> try contradiction
  rename_i post
  obtain ⟨n,path⟩ := executed ro code run
  have done : Chain img src [] p.masks q [] := .done post
  obtain ⟨_,rest⟩ := Segment.prepend path (Chain.completes ro rfl done)
  obtain ⟨_,prefixPath⟩ := entry
  exact ⟨_,prefixPath.join rest⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
