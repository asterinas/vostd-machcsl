import M0.Certificates.Family.Queries.SkipFeature.Link
import M0.Certificates.Family.Queries.SkipFeature.Parse

/-! Compose ordinary checked blocks, whole subtree calls, property reads
and shared ISA scans. Only batch boundaries carry a cut. Neither kind
of parser call needs a recorded instruction count or internal trace. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

open Feature Feature.Mixed

inductive Op where
  | blocks (n : Nat)
  | skip
  | parse

def Op.next (img : Image) (src : File) (c : Cut) : Op → Option Cut
  | .blocks n => Family.advance (probeMask src) (Feature.data img src) c n
  | .skip => extension.resume src c
  | .parse => property src c

def batch (img : Image) (src : File) (c : Cut) : List Op → Option Cut
  | [] => some c
  | op::xs => do batch img src (← op.next img src c) xs

inductive Step where
  | piece (ops : List Op) (target : Cut)
  | scan (ref : ScanRef)

structure Plan where
  book : List Scan
  steps : List Step
  masks : Masks

inductive Chain (img : Image) (src : File) (book : List Scan) (ms : Masks) :
    Cut → List Step → Prop where
  | done {c} (post : FinalFor ms c) : Chain img src book ms c []
  | piece {c t ops xs} (hit : batch img src c ops = some t)
      (rest : Chain img src book ms t xs) : Chain img src book ms c (.piece ops t::xs)
  | scan {c r xs} (hit : ScanRef.check book img src (probeMask src) c r = true)
      (rest : Chain img src book ms r.out xs) : Chain img src book ms c (.scan r::xs)

def Plan.valid (p : Plan) (img : Image) (src : File) (c : Cut) : Prop :=
  p.book.all Scan.checked = true ∧ Chain img src p.book p.masks c p.steps

def Plan.ops (p : Plan) := p.steps.flatMap fun
  | .piece xs _ => xs
  | .scan _ => []

def Plan.calls (p : Plan) := p.ops.countP (fun | .skip => true | _ => false)
def Plan.properties (p : Plan) := p.ops.countP (fun | .parse => true | _ => false)
def Plan.probes (p : Plan) := p.steps.countP (fun | .scan _ => true | _ => false)

/-- Length outside the structural parser calls. -/
def Plan.explicitBlocks (p : Plan) := (p.steps.map fun
  | .piece xs _ => (xs.map fun | Op.blocks n => n | _ => 0).sum
  | .scan r => r.count).sum

variable {img : Image} {src dt : File} {c t : Cut} {ms : Masks} {book : List Scan}
  {xs : List Step} {n : Nat} {p : Plan}

def Completes (img : Image) (src : File) (c : Cut) (ms : Masks) : Prop :=
  ∃ n, ∀ {dt}, Agreement (probeMask src) src dt →
    ∃ t, Feature.Path (Feature.data img dt) c t n ∧ FinalFor ms t

theorem Segment.prepend (first : Segment img src c t n) (rest : Completes img src t ms) :
    Completes img src c ms := by
  obtain ⟨k,tail⟩ := rest
  refine ⟨n+k,?_⟩
  intro dt agree
  exact FindNext.Cpus.ISA.Segment.follow first agree (tail agree)

private theorem prepend {ops : List Op}
    (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : batch img src c ops = some t) (rest : Completes img src t ms) :
    Completes img src c ms := by
  induction ops generalizing c with
  | nil => cases ok; exact rest
  | cons op ops ih =>
    rw [batch] at ok
    obtain ⟨u,hit,later⟩ := Option.bind_eq_some_iff.mp ok
    have tail := ih later
    cases op with
    | blocks n =>
      obtain ⟨m,finish⟩ := tail
      refine ⟨n+m,?_⟩
      intro dt agree
      obtain ⟨_,body,post⟩ := finish agree
      exact ⟨_,Path.trans (Path.ofAdvance ((agree.features img).advance_ok hit)) body,post⟩
    | skip =>
      obtain ⟨_,first⟩ := resumed ro hit
      exact Segment.prepend first tail
    | parse =>
      obtain ⟨_,first⟩ := property_verified ro hit
      exact Segment.prepend first tail

theorem Chain.completes (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (code : book.all Scan.checked = true) (chain : Chain img src book ms c xs) :
    Completes img src c ms := by
  induction chain with
  | @done c post =>
    exact ⟨0,fun _ => ⟨c,Path.weaken rfl rfl (fun _ h => h),post⟩⟩
  | piece hit _ ih => exact prepend ro hit ih
  | @scan c r xs hit _ ih =>
    obtain ⟨m,tail⟩ := ih
    refine ⟨r.count+m,?_⟩
    intro dt agree
    obtain ⟨_,body,post⟩ := tail agree
    exact ⟨_,Path.trans (unframe (ScanRef.path code agree hit)) body,post⟩

theorem selected (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (entry : ∃ n, FindNext.Cpus.ISA.Prefix img src c n)
    (ok : p.valid img src c) : ∃ n, FeatureProof img src n p.masks := by
  obtain ⟨n,first⟩ := entry
  obtain ⟨m,last⟩ := ok.2.completes ro ok.1
  exact ⟨n+m,first.join last⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature
