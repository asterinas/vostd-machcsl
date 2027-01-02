import M0.Certificates.Family.Queries.SkipFeature.Direct
import M0.Certificates.Family.Queries.SkipFeature.Chain

/-! Direct ISA scans need only the live input slice. Duplicate inputs
can share an existing relocatable scan. Both variants recompute the
return cut before running the outer iterator's next batch. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
open MachCSL M0.Early M0.Mapped Feature Feature.Mixed

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

inductive Action where
  | batch (phases : List Phase)
  | parse
  | cached (index : Nat)

structure Schedule where
  book : List Scan
  actions : List Action
  masks : Masks

/-- One extra ordinary block enters the string validator. The list
parser starts directly at the first counted segment or block. -/
structure Work where
  segments : Nat
  ordinary : Nat

def Work.plus (a b : Work) : Work := ⟨a.segments+b.segments,a.ordinary+b.ordinary⟩

def Action.eval (img : Image) (src : File) (book : List Scan) (fuel : Nat) (c : Cut) :
    Action → Option (Work × Cut)
  | .batch phases =>
    (sequence (Phase.next img src) c phases).map fun t => (⟨0,0⟩,t)
  | .parse =>
    (scan img src c fuel).map fun (cost,t) => (⟨cost.calls,cost.ordinary + if c.pc = Scan.listEntry then 0 else 1⟩,t)
  | .cached index => do
    let s ← book[index]?
    let t ← s.applyAt img src (probeMask src) c
    return (⟨0,0⟩,t)

def execute (img : Image) (src : File) (book : List Scan) (fuel : Nat) :
    Cut → List Action → Option (Work × Cut)
  | c, [] => some (⟨0,0⟩,c)
  | c, op::ops => do
    let (first,t) ← Action.eval img src book fuel c op
    let (rest,q) ← execute img src book fuel t ops
    return (first.plus rest,q)

def Schedule.measure (p : Schedule) (img : Image) (src : File) (fuel : Nat) (c : Cut) :
    Option Work := do
  let (cost,q) ← execute img src p.book fuel c p.actions
  if FinalFor p.masks q then some cost else none

def Schedule.Valid (p : Schedule) (img : Image) (src : File) (fuel : Nat) (c : Cut)
    (work : Work) :=
  p.book.all Scan.checked = true ∧ p.measure img src fuel c = some work

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
