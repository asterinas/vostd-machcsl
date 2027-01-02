import Verification.M0.Search.Processor
import M0.Certificates.Generation.Iterator

/-! A header is verified once per name length and alignment, independently
of the input file. The file fixes its own child boundaries and nesting
depth. Only the resulting machine execution lengths require choice. -/
namespace M0.FileChecks.Structural
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Iterators where
  headers : List Queries.Iterator.Header

namespace Iterators
open Family.Queries.Iterator

def accepts (lib : Iterators) (dt : File) : Bool :=
  (Fdt.parse dt).isSome && covers lib.headers image dt (Queries.Iterator.children dt) true

variable (lib : Iterators) (dt : File)

/-- The child classification and all positions stay ordinary data.
Selecting a witness here affects only how many blocks the call ran. -/
noncomputable def fill : (xs : List Child.Item) → (first : Bool) →
    covers lib.headers image dt xs first = true → List Child.Item
  | [],_,_ => []
  | x::xs,_,ok =>
    let k := Classical.choose (covered maskCheck ok)
    ⟨{x.step with blocks := k},x.kind⟩ :: fill xs false (tail ok)

theorem filled (xs : List Child.Item) (first : Bool)
    (ok : covers lib.headers image dt xs first = true) :
    Family.walk image dt (lib.fill dt xs first ok) first = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [fill,Family.walk]
    exact Bool.and_eq_true_iff.mpr ⟨Classical.choose_spec (covered maskCheck ok),ih false (tail ok)⟩

noncomputable def schedule (ok : lib.accepts dt = true) : Child.Schedule :=
  ⟨Queries.parent dt,Queries.firstChild dt,
    lib.fill dt (Queries.Iterator.children dt) true (Bool.and_eq_true_iff.mp ok).2⟩

theorem walk (ok : lib.accepts dt = true) :
    Family.walk image dt (lib.schedule dt ok).items true = true :=
  lib.filled dt _ _ (Bool.and_eq_true_iff.mp ok).2

end Iterators

elab "iterator_header% " off:num ", " len:num : term => do
  match Queries.Iterator.header off.getNat len.getNat with
  | .ok x => return toExpr x
  | .error e => throwError "{e}"

private def emitHeaders (name : Ident) (shapes : Array (Nat × Term)) : CommandElabM Unit := do
  let mut entries := #[]
  for (width,shape) in shapes do
    let item := suffix name s!"Shape{entries.size}"
    let len := Syntax.mkNumLit (toString width)
    elabCommand (← `(private def $item : Pattern.ChildShape := $shape))
    entries := entries.push (← `((⟨$len,$item,by kernel_rfl⟩ : Queries.Iterator.Header)))
  elabCommand (← `(def $name : Iterators := ⟨[$entries,*]⟩))

elab "derive_iterators " lengths:num,+ " as " name:ident : command => do
  let mut shapes := #[]
  for len in lengths.getElems do
    for k in [0,4] do
      let off := Syntax.mkNumLit (toString k)
      shapes := shapes.push (len.getNat,← `(iterator_header% $off, $len))
  emitHeaders name shapes

elab "iterator_sample% " src:ident ", " start:num ", " len:num : term => do
  let dt ← embedded src
  let pos := start.getNat
  let bytes := (List.range len.getNat).map fun i => dt.byte (pos + 4 + i)
  match Queries.Iterator.header (pos%8) len.getNat bytes (M0.Early.roBytes image) with
  | .ok x => return toExpr x
  | .error e => throwError "{e}"

/-- Keep distinct long names at the same alignment. Their wide loads
need not agree. Short ASCII names can share a single symbolic header. -/
def deriveHeaders (src name : Ident) (dt : File) : CommandElabM Unit := do
  let some tree := Fdt.parse dt | return
  let mut seen := #[]
  let mut shapes := #[]
  for item in Queries.Iterator.children dt, node in tree.children do
    let pos := Queries.Iterator.stream dt item.step
    let width := item.step.length
    let key := (pos%8,width,if width < 16 then [] else node.name)
    if seen.contains key then continue
    seen := seen.push key
    let start := Syntax.mkNumLit (toString pos)
    let len := Syntax.mkNumLit (toString width)
    shapes := shapes.push (width,← `(iterator_sample% $src, $start, $len))
  emitHeaders name shapes

def iterators? (src : Ident) := find src ``Iterators ``Iterators.accepts

def iteratorRoute (src r entryProof walk : Ident) (processors heads : Name) : CommandElabM Unit := do
  let ok := suffix walk "Covered"
  let lib := mkCIdent heads
  logInfo m!"Checking all /cpus child calls structurally with {heads}"
  elabCommand (← `(theorem $ok : Iterators.accepts $lib $src = true := by kernel_rfl))
  entry src r entryProof processors (← `(Iterators.schedule $lib $src $ok))
  elabCommand (← `(theorem $walk :
    Family.walk image $src (Child.Route.children $r).items true = true :=
      Iterators.walk $lib $src $ok))

end M0.FileChecks.Structural
