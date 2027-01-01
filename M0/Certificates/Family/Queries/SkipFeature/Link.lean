import M0.Certificates.Family.Queries.SkipFeature.Proof

/-! The complete machine-call rule is driven by the actual DTB cursor
and the computed maximum live nesting depth. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {a : Site} {img : Image} {src dt : File} {c t : Cut} {q : Model}
  {j limit stop depth n : Nat}

theorem skip (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (small : src.size < 2^64) (size : limit ≤ src.size) (signed : limit < 2^63)
    (space : a.space depth) (call : a.call c limit j)
    (parsed : Tree.decode src (scanMask src) limit j true = some (stop,depth)) :
    ∃ n, Segment img src c (a.target c limit stop) n := by
  have allowed (i : Nat) (ok : i < a.top+16 ∨ a.point ≤ i ∧ i < a.point+16) :
      (a.data img src).writable i = true := decide_eq_true ok
  have footprint := space
  obtain ⟨al,ptr,room,below,fits,_⟩ := footprint
  obtain ⟨cap,scratch,frames⟩ :=
    SkipEnter.Properties.capacitySplit allowed al ptr room below fits
  have actual := call
  obtain ⟨_,stack,cur,ret,arg,_,p,l,_⟩ := actual
  have entry : SkipEnter.Function.Input c.model a.stack a.cursor a.ret j limit :=
    ⟨stack,cur,ret,p.slot,l.slot⟩
  obtain ⟨_,tree⟩ := Tree.ofBytes size parsed
  obtain ⟨n,t,path,out⟩ := SkipEnter.Properties.run (dt:=src) (d:=a.data img src)
    ⟨rfl,rfl,small⟩ ro (a.region.descriptor _ _) size signed cap entry arg tree scratch frames
  exact ⟨n,transfer path call space out⟩

theorem resumed (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : a.resume src c = some t) : ∃ n, Segment img src c t n := by
  unfold Site.resume at ok
  split at ok <;> try contradiction
  obtain ⟨⟨stop,depth⟩,parsed,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at rest
  split at rest <;> try contradiction
  rename_i h
  obtain ⟨small,size,signed,space,call⟩ := h
  cases rest
  exact skip ro small size signed space call parsed

end M0.Runtime.Reloc.Family.Queries.SkipFeature
