import M0.Certificates.Family.Queries.SkipFeature.Link
import M0.Certificates.Family.Queries.SkipFeature.Lookup.Call
import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Child
import M0.Certificates.Family.Queries.SkipFeature.Walk.Link
import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Link

/-! The child and property loops consume input from the caller. Both
can fall back to checking an individual call. Only batch boundaries
carry a cut. A search records its checked field count. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

open Feature Feature.Mixed

inductive Op where
  | blocks (n : Nat)
  | walk
  | readText
  | bytes
  | child (route : Delimiter.Branch)
  | skip
  | parse
  | query (fields : Nat)

private def byteRule (img : Image) (src : File) :=
  let h := probeMask src
  let d := Feature.data img src
  Segments.Rule.atPC Delimiter.start (Delimiter.rule h d) (Segments.bytes h d)

def Op.next (img : Image) (src : File) (c : Cut) : Op → Option Cut
  | .blocks n => Family.advance (probeMask src) (Feature.data img src) c n
  | .walk => Walk.step src c
  | .readText => PropertyText.read src c
  | .child route => do
    let (found,t) ← Delimiter.classify (probeMask src) (Feature.data img src) c
    if found = route then some t else none
  | .bytes => ((byteRule img src).apply c.pc c.model).map Prod.snd
  | .skip => extension.resume src c
  | .parse => property src c
  | .query fields => do
    let (n,t) ← Lookup.invoke img src c
    if n = fields then some t else none

def sequence {α : Type} (step : Cut → α → Option Cut) (c : Cut) : List α → Option Cut
  | [] => some c
  | op::xs => do sequence step (← step c op) xs

def batch (img : Image) (src : File) := sequence (Op.next img src)

/-- Include fixed call adapters in ordinary work. Byte loops and ISA scans
are accounted for separately. -/
def Op.ordinaryBlocks : Op → Nat
  | .blocks n => n
  | .query _ => 2 * Lookup.adapters
  | .child b => b.ordinary
  | _ => 0

variable {img : Image} {src dt : File} {c t u : Cut} {n k : Nat}

open private M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA.independent
  from M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Proof

private theorem compose (r q : Regs) (t : Cut) :
    Substitution.cut r (Substitution.cut q t) =
      Substitution.cut (Substitution.regs r q) t := by
  have same (x : Value) :
      Substitution.value r (Substitution.value q x) = Substitution.value (Substitution.regs r q) x := by
    cases x <;> rfl
  have eq : Substitution.model r (Substitution.model q t.model) =
      Substitution.model (Substitution.regs r q) t.model := by
    unfold Substitution.model
    congr 1
    · exact funext (fun i => same (t.model.regs i))
    · rw [List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply,Substitution.cell,same]
  rw [Substitution.cut,Substitution.cut,Cut.thaw,eq]
  rfl

theorem Segment.trans (left : Segment img src c u n) (right : Segment img src u t k) :
    Segment img src c t (n+k) := by
  intro actual agree
  obtain ⟨r,first,gp⟩ := left agree
  obtain ⟨q,last,kept⟩ := right agree
  refine ⟨Substitution.regs r q,?_,?_⟩
  · rw [← compose]
    exact first.trans (Substitution.path r
      (M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA.independent img actual r) last)
  rw [Substitution.get,kept]
  exact gp

private theorem exactCut (d : Data) (c : Cut) :
    Feature.Path d c (Substitution.cut Value.reg c) 0 := by
  have same (x : Value) : Substitution.value Value.reg x = x := by cases x <;> rfl
  have eq : Substitution.model Value.reg c.model = c.model := by
    unfold Substitution.model
    have regs : Substitution.regs Value.reg c.model.regs = c.model.regs := funext fun i => same _
    have cell : Substitution.cell Value.reg = id := by
      funext x
      cases x
      simp only [Substitution.cell,same]
      rfl
    rw [regs,cell,List.map_id]
  intro e bank m st acc mem
  change ∃ u, program.run bank c.pc (c.model.state e st m) 0 =
      some (c.pc,(Cut.freeze c.pc (Substitution.model Value.reg c.model)).model.state e u m) ∧
    Match e u (Substitution.model Value.reg c.model).cells ∧ Allows d st u
  rw [eq,Cut.thaw]
  exact ⟨st,rfl,mem,Allows.refl d st⟩

theorem Segment.refl (img : Image) (src : File) (c : Cut) : Segment img src c c 0 := by
  intro actual _
  exact ⟨Value.reg,exactCut _ c,rfl⟩

theorem Segment.advance (hit : Family.advance (probeMask src) (Feature.data img src) c n = some t) :
    Segment img src c t n := by
  intro actual agree
  exact ⟨Value.reg,Path.trans (Path.ofAdvance ((agree.features img).advance_ok hit)) (exactCut _ t),rfl⟩

theorem Op.sound {op : Op} (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (hit : op.next img src c = some t) : ∃ n, Segment img src c t n := by
  cases op with
  | blocks n =>
    exact ⟨_,Segment.advance hit⟩
  | child _ =>
    dsimp only [Op.next] at hit
    obtain ⟨⟨_,_⟩,call,ok⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    obtain ⟨_,_,_,path⟩ := Delimiter.classified call
    exact ⟨_,Segment.advance path⟩
  | bytes =>
    obtain ⟨⟨n,t⟩,read,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    have path : Family.advance (probeMask src) (Feature.data img src) c n = some t := by
      have full := (byteRule img src).sound read
      rwa [Family.advance,Cut.thaw] at full
    exact ⟨_,Segment.advance path⟩
  | walk =>
    exact Walk.verified ro hit
  | readText =>
    exact PropertyText.verified ro hit
  | skip =>
    exact resumed ro hit
  | parse =>
    exact property_verified ro hit
  | query _ =>
    obtain ⟨⟨_,_⟩,search,eq⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    obtain ⟨_,_,first⟩ := Lookup.invoked ro search
    exact ⟨_,first⟩

theorem sequence_sound {α : Type} {step : Cut → α → Option Cut} {ops : List α}
    (sound : ∀ {c t : Cut} {op : α}, step c op = some t → ∃ n, Segment img src c t n)
    (ok : sequence step c ops = some t) : ∃ n, Segment img src c t n := by
  induction ops generalizing c with
  | nil =>
    cases ok
    exact ⟨0,Segment.refl _ _ _⟩
  | cons op ops ih =>
    rw [sequence] at ok
    obtain ⟨u,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,first⟩ := sound hit
    obtain ⟨_,last⟩ := ih rest
    exact ⟨_,Segment.trans first last⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature
