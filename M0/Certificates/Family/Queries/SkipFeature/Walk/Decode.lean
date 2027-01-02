import M0.Certificates.Family.Queries.SkipFeature.Walk.Spec

/-! Each tag probe uses the cursor carried by the iterator. A child is
decoded once for the name and the entire recursive skip, including all
of its properties. Padding and closing tags require no name decoder. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipTail (Tail)
open SkipReturn (Forest)
open SkipEnter.Function (Tree)
open private M0.Runtime.Reloc.Family.Queries.SkipTail.toTail from M0.Certificates.Family.Queries.Boundary

inductive Visit where
  | finished
  | child (pos stop len : Nat)

def Visit.Valid (f : Frame) (dt : File) (mask : Mask) (limit j : Nat) : Visit → Prop
  | .finished => ∃ pos, pos+4 ≤ limit ∧ Tail dt mask j pos .endNode
  | .child pos stop n => ∃ key depth,
    pos+4 ≤ limit ∧ Tail dt mask j pos .child ∧
    Tree dt mask limit pos stop depth key true ∧
    key.length = n ∧ 80*(depth+1)+192 ≤ f.top

def decode (f : Frame) (dt : File) (mask : Mask) (limit j : Nat) : Option Visit := do
  let (pos,tag) ← Fdt.unpad dt j ((limit-j)/4)
  if pos+4 ≤ limit ∧ mask.outside j (pos+4-j) then
    if tag = 2 then return .finished
    else if tag = 1 then
      let (key,atPos) ← Forest.readHead dt mask limit ((limit-pos)/4) pos true
      let (stop,depth) ← Forest.decode dt mask limit atPos true
      if 80*(depth+1)+192 ≤ f.top then return .child pos stop key.length
      else none
    else none
  else none

theorem sound {visit : Visit} (size : limit ≤ dt.size)
    (seen : decode f dt mask limit j = some visit) :
    Visit.Valid f dt mask limit j visit := by
  unfold decode at seen
  obtain ⟨⟨pos,tag⟩,tags,seen⟩ := Option.bind_eq_some_iff.mp seen
  dsimp only at seen
  split at seen <;> try contradiction
  rename_i visible
  obtain ⟨room,outside⟩ := visible
  split at seen
  · rename_i endTag
    subst tag
    cases seen
    exact ⟨pos,room,M0.Runtime.Reloc.Family.Queries.SkipTail.toTail (kind:=.endNode)
      tags (by omega) (Nat.le_refl _) outside⟩
  split at seen <;> try contradiction
  rename_i beginTag
  subst tag
  obtain ⟨⟨key,atPos⟩,head,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨⟨stop,depth⟩,forest,seen⟩ := Option.bind_eq_some_iff.mp seen
  dsimp only at seen
  split at seen <;> try contradiction
  rename_i enough
  cases seen
  obtain ⟨word,label,fields⟩ := Forest.readHead_ok size (Fdt.unpad_bound tags).2.2.1 head
  exact ⟨key,depth,room,M0.Runtime.Reloc.Family.Queries.SkipTail.toTail (kind:=.child)
      tags (by omega) (Nat.le_refl _) outside,
    ⟨word,label,atPos,fields,Forest.ofBytes size forest⟩,rfl,enough⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
