import M0.Certificates.Family.Queries.SkipFeature.Usable.Select
import M0.Certificates.Family.Queries.SkipFeature.Walk.Edge
import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Wide

/-! Compose the direct parser contracts and the entire usableHarts
call. A phase records no intermediate machine states. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

open Feature Feature.Mixed

inductive Phase where
  | op (action : Op)
  | usable (route : Usable.Route)
  | resume (edge : Walk.Edge)
  | wide (route : Delimiter.Branch)

/-- Expand only for cost reporting. Verification reconstructs the
profile from the actual CPU object and the FDT fields at its cursor. -/
def Phase.ops : Phase → List Op
  | .op a => [a]
  | .usable p => p.ops
  | .resume b => [.blocks b.blocks]
  | .wide b => [.child b]

/-- A wide name reconstructs its own aligned and byte loops. Count
that call separately from the fixed scalar adapters. -/
def Phase.ordinaryBlocks : Phase → Nat
  | .wide _ => 0
  | step => (step.ops.map Op.ordinaryBlocks).sum

def Phase.next (img : Image) (src : File) (c : Cut) : Phase → Option Cut
  | .op action => action.next img src c
  | .resume b => b.run img src c
  | .wide expected => do
    let (route,t) ← Delimiter.Wide.classify img src c
    if route = expected then some t else none
  | .usable expected => do
    let (route,t) ← Usable.dispatch img src c
    if route = expected then some t else none

theorem Phase.sound {img : Image} {src : File} {c t : Cut} {phase : Phase}
    (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (hit : phase.next img src c = some t) : ∃ n, Segment img src c t n := by
  cases phase with
  | op action => exact Op.sound (op:=action) ro hit
  | resume b =>
    obtain ⟨_,path⟩ := Walk.Edge.verified (k:=b) hit
    exact ⟨_,Segment.advance path⟩
  | wide expected =>
    dsimp only [Phase.next] at hit
    obtain ⟨⟨_,_⟩,call,ok⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact (Delimiter.Wide.classified ro call).2.2
  | usable expected =>
    dsimp only [Phase.next] at hit
    obtain ⟨⟨_,_⟩,body,ok⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    obtain ⟨_,n,path⟩ := Usable.dispatched ro body
    exact ⟨n,path⟩

inductive Step where
  | piece (ops : List Phase) (target : Cut)
  | scan (ref : ScanRef)

structure Plan where
  book : List Scan
  steps : List Step
  masks : Masks

inductive Chain (img : Image) (src : File) (book : List Scan) (ms : Masks) :
    Cut → List Step → Prop where
  | done {c} (post : FinalFor ms c) : Chain img src book ms c []
  | piece {c t ops xs} (hit : sequence (Phase.next img src) c ops = some t)
      (rest : Chain img src book ms t xs) : Chain img src book ms c (.piece ops t::xs)
  | scan {c r xs} (hit : ScanRef.check book img src (probeMask src) c r = true)
      (rest : Chain img src book ms r.out xs) : Chain img src book ms c (.scan r::xs)

def Plan.valid (p : Plan) (img : Image) (src : File) (c : Cut) : Prop :=
  p.book.all Scan.checked = true ∧ Chain img src p.book p.masks c p.steps

def Plan.phases (p : Plan) := p.steps.flatMap fun
  | .piece xs _ => xs
  | .scan _ => []

def Plan.ops (p : Plan) := p.phases.flatMap Phase.ops
def Plan.usableCalls (p : Plan) := p.phases.countP (fun | .usable _ => true | _ => false)
/-- Ordinary blocks without a fixed call or branch contract. -/
def Plan.fallbackBlocks (p : Plan) := (p.phases.map fun
  | .op (.blocks n) => n
  | _ => 0).sum

def Plan.wideCalls (p : Plan) := p.phases.countP (fun | .wide _ => true | _ => false)
def Plan.walks (p : Plan) := p.ops.countP (fun | .walk => true | _ => false)
def Plan.children (p : Plan) := p.ops.filterMap (fun | .child route => some route | _ => none)
def Plan.byteLoops (p : Plan) :=
  p.ops.countP (fun | .bytes => true | .child b => b.compared | _ => false)
def Plan.strings (p : Plan) := p.ops.countP (fun | .readText => true | _ => false)
def Plan.singleSkips (p : Plan) := p.ops.countP (fun | .skip => true | _ => false)
def Plan.searches (p : Plan) := p.ops.filterMap (fun | .query n => some n | _ => none)
def Plan.singleReads (p : Plan) := p.ops.countP (fun | .parse => true | _ => false)
def Plan.properties (p : Plan) := p.searches.sum + p.singleReads
def Plan.probes (p : Plan) := p.steps.countP (fun | .scan _ => true | _ => false)

def Plan.ordinaryBlocks (p : Plan) := (p.phases.map Phase.ordinaryBlocks).sum
def Plan.sharedBlocks (p : Plan) :=
  (p.steps.map fun | .scan r => r.count | _ => 0).sum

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

theorem Chain.completes (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (code : book.all Scan.checked = true) (chain : Chain img src book ms c xs) :
    Completes img src c ms := by
  induction chain with
  | @done c post =>
    exact ⟨0,fun _ => ⟨c,Path.weaken rfl rfl (fun _ h => h),post⟩⟩
  | piece hit _ ih =>
    obtain ⟨_,path⟩ := sequence_sound (Phase.sound ro) hit
    exact Segment.prepend path ih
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
