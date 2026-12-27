import M0.Certificates.Family.Queries.Cost
import M0.Certificates.Checks.ISA.Reads

/-! A search consists of straight stretches between variable-size subtrees.
Each stretch has one proof for the linked program, independent of the file,
its node count and the values of its parameters. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

structure Piece where
  initial : ISA.Snapshot
  final : ISA.Snapshot
  buckets : List (List Pattern.Probe)

namespace Piece

def reads (s : Piece) : Footprint := ⟨ISA.index,s.buckets⟩

variable [Stack.Window]

def checked (s : Piece) (write : Nat → Bool) (n : Nat) : Bool :=
  match Pattern.run s.reads write s.initial.pc s.initial.state n with
  | none => false
  | some (pf,t) => pf == s.final.pc && decide (Same t s.final.state)

theorem correct {s : Piece} {p : Params} {d : Data} {h : Mask} {n : Nat}
    (code : s.checked d.writable n = true)
    (obs : Probe.accepts s.reads p h d = true) :
    Family.advance h d (s.initial.cut p) n = some (s.final.cut p) := by
  unfold checked at code
  split at code
  · contradiction
  rename_i pf t hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  have rr := run_ok (d := d) (writable := d.writable) rfl obs hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  unfold Family.advance ISA.Snapshot.cut
  rw [Cut.thaw]
  change (Family.run h _ s.initial.pc _ _).map _ = _
  rw [rr]
  rfl

end Piece

def argsWrite (j : Nat) : Bool := j < 0xe70 || (0x3e80 ≤ j && j < 0x3f28)
def deepWrite (j : Nat) : Bool := j < 0x6d10 || (0x9d20 ≤ j && j < 0x9e40)

structure Checked (w : Stack.Window) (write : Nat → Bool) (n : Nat) where
  piece : Piece
  code : @Piece.checked w piece write n = true

end M0.Runtime.Reloc.Family.Queries
