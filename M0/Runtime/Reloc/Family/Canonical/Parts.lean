import M0.Runtime.Reloc.Pattern.ISA.Tail
import M0.Runtime.Reloc.Pattern.ISA.LeadApply
import M0.Runtime.Reloc.Pattern.Sweep.Focus

/-! The ISA loop has a fixed set of linked instruction proofs. Instantiate
their endpoints from the status offsets in the file, without tracing a
branch or storing snapshots supplied by an external generator. -/
namespace M0.Runtime.Reloc.Feature.Canonical
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family Pattern Pattern.ISA

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev Parts := List Tail.Part

/-- Absolute offsets of the five-byte status properties in file order.
Reject incomplete slot lists, including missing or short properties. -/
def positions (src : File) : Option (List Nat) := do
  let tree ← Fdt.parse src
  (tree.children.filter (·.named "cpu")).mapM fun node => do
    let field ← node.get "status"
    guard (field.len == 5)
    return field.off

/-- A bad parameter proposal gives no parts. The guard below rejects
an empty list, including the dummy endpoint. -/
def endpoint : Parts → Cut
  | [] => ⟨0,[],[]⟩
  | [u] => u.segment.final.cut u.params
  | _::v::vs => endpoint (v::vs)

def cost (xs : Parts) := (xs.map fun u => u.segment.count).sum

def sees (img : Image) (dt : File) (h : Mask) (c : Cut) (u : Tail.Part) :=
  same c (u.segment.initial.cut u.params) &&
    Sweep.observes u.segment.reads u.params h (framed img dt)

def visible (img : Image) (dt : File) (h : Mask) : Cut → Parts → Bool
  | _, [] => false
  | c, [u] => sees img dt h c u
  | c, u::v::vs => sees img dt h c u &&
      visible img dt h (u.segment.final.cut u.params) (v::vs)

variable {img : Image} {src dt : File} {h : Mask} {c t : Cut} {xs : Parts} {d : Data} {n : Nat}

private theorem sees_ok {u : Tail.Part} (ok : sees img dt h c u = true) :
    u.use img dt h c = some (u.segment.final.cut u.params) := by
  unfold sees at ok
  rw [Sweep.observes_eq] at ok
  exact ite_eq_left ok

theorem visible_ok (ok : visible img dt h c xs = true) :
    Tail.batch img dt h c xs = some (cost xs,endpoint xs) := by
  induction xs generalizing c with
  | nil => contradiction
  | cons u us ih =>
    cases us with
    | nil =>
      rw [visible] at ok
      rw [Tail.batch,sees_ok ok,Option.map_some,endpoint]
      simp [cost]
    | cons v vs =>
      rw [visible,Bool.and_eq_true] at ok
      rw [Tail.batch,endpoint]
      simp only [sees_ok ok.1,bind,Option.bind,ih ok.2,cost,List.map_cons,List.sum_cons]
      rfl

theorem singleton [Stack.Window] {post : Cut → Prop}
    (step : Family.advance h d c n = some t) (out : post t) :
    Family.checked h d post c [(n,t)] := by
  refine Family.push step ⟨?_,out⟩
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp step
  unfold Family.advance
  rw [Cut.thaw]
  rfl

theorem check {post : Cut → Prop}
    (ok : visible img dt h c xs = true) (out : post (endpoint xs)) :
    Family.checked h (framed img dt) post c [(cost xs,endpoint xs)] :=
  singleton (Tail.batch_ok (visible_ok ok)) out

/-- During the next-child read the remaining length is relative to
the following node. The probe itself stays relative to this slot. -/
def binding (src : File) (pos : Nat) (move : Bool) : Option Params :=
  let base := pos-72
  let rel := base - Fdt.word src 8
  let skipBytes := if move then 400 else 0
  parameters base (Fdt.word src 12 - 4) (Fdt.word src 36 - (rel+skipBytes) - 512)
    (if move then src.byte (base+408) - 1 else 0)
    (src.byte (base+409) - 1) (src.byte (base+410) - 1)
    ((formAt src base).length - 5) 0

def atSlot (src : File) (pos : Nat) (snap : Snapshot) : Cut :=
  match binding src pos false with
  | none => ⟨0,[],[]⟩
  | some p => snap.cut p

def inspect (src : File) (pos : Nat) : Parts :=
  match binding src pos false with
  | none => []
  | some p => [⟨probe,p,probeChecked⟩]

def toNext (src : File) (pos : Nat) (last off : Bool) : Parts :=
  if last then
    let c := atSlot src pos (if off then entry else resume)
    (Tail.route src off c).getD []
  else
    match binding src pos true with
    | none => []
    | some p =>
      let a : Arm := if off then .disabled else .resume
      let f := formAt src (pos-72+400)
      [⟨a.segment f,p,a.checked f⟩]

def beginAt (src : File) (pos : Nat) := atSlot src pos entry
def returnAt (src : File) (pos : Nat) := atSlot src pos resume

def joinAt (src : File) (pos : Nat) : List Nat → Cut
  | q::_ => beginAt src q
  | [] => {endpoint (toNext src pos true true) with cells := []}

/-- Internal adapter for the existing mask-intersection and launch
theorems. PC, registers, stack facts and lengths all come from the
linked segment definitions and the file. -/
def round (src : File) (pos : Nat) (rest : List Nat) : Round :=
  let item := fun xs : Parts => [(cost xs,endpoint xs)]
  ⟨pos,item (toNext src pos rest.isEmpty true),item (inspect src pos),
   returnAt src pos,item (toNext src pos rest.isEmpty false),joinAt src pos rest⟩

def rounds (src : File) : List Nat → List Round
  | [] => []
  | i::is => round src i is :: rounds src is

def first (src : File) : Cut :=
  match Lead.binding src with
  | some p => (Lead.target (Lead.form src)).cut p
  | none => ⟨0,[],[]⟩

def plan (src : File) (is : List Nat) : Plan :=
  ⟨[(Lead.count (Lead.form src),first src)],beginAt src (is.headD 0),rounds src is⟩

end M0.Runtime.Reloc.Feature.Canonical
