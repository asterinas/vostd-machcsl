import M0.Certificates.Family.Traversal
import M0.Certificates.Family.Queries.Piece
import M0.Certificates.Checks.Instance

/-! A root search may inspect any finite prefix of a noncanonical
structure. The count and symbolic execution are shared across files.
The entry state, observed bytes and full output contract are per use. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early Family Family.Queries

structure LookupShape where
  blocks : Nat
  piece : Piece

namespace LookupShape

variable [Stack.Window]

def checked (x : LookupShape) (write : Nat → Bool) :=
  x.piece.checked write x.blocks

def fits (x : LookupShape) (params : Option Params) (h : Mask) (d : Data) (start : Cut)
    (post : Cut → Prop) [∀ t, Decidable (post t)] : Bool :=
  match params with
  | none => false
  | some p =>
    ISA.same (x.piece.initial.cut p) start &&
    x.piece.accepts p h d && decide (post (x.piece.final.cut p))

end LookupShape
end M0.Runtime.Reloc.Pattern
