import M0.Certificates.Family.Queries.SkipFeature.Usable.Proof

/-! One guarded operation per usableHarts call. The operation carries
a branch summary. It contains no intermediate cuts or loop lengths. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)
open Fdt.Format (Token Head)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {img : Image} {dt : File} {c t : Cut} {p : Profile}

def args (c : Cut) : Option Call := do
  let .lit ret := c.model.regs.get 1 | none
  let .lit obj := c.model.regs.get 10 | none
  let some (.ptr name) := Reloc.lookup (offset (obj+56)) 8 c.cells | none
  let some (.lit len) := Reloc.lookup (offset (obj+64)) 8 c.cells | none
  let some (.ptr pos) := Reloc.lookup (offset (obj+80)) 8 c.cells | none
  return ⟨obj,ret,name.toNat,len.toNat,pos.toNat⟩

def invoke (img : Image) (dt : File) (c : Cut) : Option (Call × Fdt.Node × Profile × Cut) := do
  let a ← args c
  guard (a.entry dt c)
  let node ← a.node dt
  guard (node.named "cpu")
  let p := profile dt node
  let t ← batch img dt c p.ops
  if a.post dt node c t then return (a,node,p,t)
  else none

theorem verified (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    {input : Call} {cpu : Fdt.Node} (ok : invoke img dt c = some (input,cpu,p,t)) :
    input.entry dt c ∧ input.node dt = some cpu ∧ cpu.named "cpu" = true ∧
      p = profile dt cpu ∧ ∃ n, Segment img dt c t n ∧
      ∀ {other}, Agreement (probeMask dt) dt other →
        ∃ u, Feature.Path (Feature.data img other) c u n ∧ input.post dt cpu c u := by
  unfold invoke at ok
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i entry
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨node,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i named
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i post
  cases ok
  obtain ⟨n,path⟩ := Call.run ro entry post body
  exact ⟨entry,read,named,rfl,n,path⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
