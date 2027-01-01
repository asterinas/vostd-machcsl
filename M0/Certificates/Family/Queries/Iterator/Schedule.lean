import M0.Certificates.Family.Queries.Iterator.Link
import M0.Certificates.Family.Queries.Layout

/-! Each linked header is checked once. Coverage for a new CPU list
needs only the observed input words and the structural subtree proof.
The result for each iterator call includes its own execution length. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL Pattern

set_option maxHeartbeats 4600000
set_option maxRecDepth 65536

structure Header where
  length : Nat
  shape : ChildShape
  checked : shape.checked (Child.counting false) = true

def Header.fits (x : Header) (img : Image) (dt : File) (first : Bool) (s : Child.Step) : Bool :=
  x.length == s.length && x.shape.offset == stream dt s % 8 &&
    accepts x.shape img dt (Child.counting first) s

def covers (headers : List Header) (img : Image) (dt : File) : List Child.Item → Bool → Bool
  | [],_ => true
  | x::xs,first => (headers.any fun h => h.fits img dt first x.step) && covers headers img dt xs false

variable {img : Image} {dt : File} {headers : List Header} {first : Bool}
  {x : Child.Item} {xs : List Child.Item}

theorem covered (ro : SkipReturn.MaskLiteral (data img dt (Child.counting false)))
    (ok : covers headers img dt (x::xs) first = true) :
    ∃ k, Family.child img dt (Child.counting first) {x.step with blocks := k} = true := by
  rw [covers] at ok
  obtain ⟨h,_,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  exact accepted (x:=h.shape) (f:=Child.counting first) ro h.checked
    (Bool.and_eq_true_iff.mp hit).2

theorem tail (ok : covers headers img dt (x::xs) first = true) :
    covers headers img dt xs false = true := by
  rw [covers] at ok
  exact (Bool.and_eq_true_iff.mp ok).2

/-- Predict only the bytes spanned by each direct child. The metadata
checker and iterator rule independently check each proposed boundary. -/
def plan (dt : File) : Nat → List Fdt.Node → List Child.Item
  | _,[] => []
  | pos,node::nodes =>
    let stop := Queries.nextChild dt pos
    let kind := if node.named "cpu" then Child.Kind.cpu (Fdt.hartId dt node).isSome else .topology
    ⟨⟨Queries.parent dt,pos,stop,node.name.length,0⟩,kind⟩ :: plan dt stop nodes

def children (dt : File) : List Child.Item :=
  plan dt (Queries.firstChild dt) (((Fdt.parse dt).map Fdt.Tree.children).getD [])

end M0.Runtime.Reloc.Family.Queries.Iterator
