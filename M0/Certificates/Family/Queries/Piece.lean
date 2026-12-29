import M0.DeviceTree.Arguments.Arguments
import M0.Certificates.Family.Queries.Layout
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
  /-- Stack cursor and gaps before variable property headers.
  The executable check verifies every proposed boundary. -/
  rootHeaders : Option (Nat × Nat × Nat × Nat × Nat)

namespace Piece

def reads (s : Piece) : Footprint := ⟨ISA.index,s.buckets⟩

variable [Stack.Window]

def path (s : Piece) : Path :=
  match s.rootHeaders with
  | none => .plain
  | some (j,n,a,b,c) => .root (Stack.addr j) n a b c .plain

def accepts (s : Piece) (p : Params) (h : Mask) (d : Data) :=
  Probe.accepts s.reads p h d && s.path.valid p h d

def checked (s : Piece) (write : Nat → Bool) (n : Nat) : Bool :=
  match s.path.run s.reads write s.initial.pc s.initial.state n with
  | none => false
  | some (pf,t) => pf == s.final.pc && decide (Same t s.final.state)

theorem correct {s : Piece} {p : Params} {d : Data} {h : Mask} {n : Nat}
    (code : s.checked d.writable n = true)
    (obs : s.accepts p h d = true) :
    Family.advance h d (s.initial.cut p) n = some (s.final.cut p) := by
  unfold checked at code
  split at code
  · contradiction
  rename_i pf t hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := d.writable) rfl obs valid hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  unfold Family.advance ISA.Snapshot.cut
  rw [Cut.thaw]
  change (Family.run h _ s.initial.pc _ _).map _ = _
  rw [rr]
  rfl

end Piece

abbrev argsWrite := Args.writable
def deepWrite (j : Nat) : Bool := j < 0x6d10 || (0x9d20 ≤ j && j < 0x9e40)

structure Checked (w : Stack.Window) (write : Nat → Bool) (n : Nat) where
  piece : Piece
  code : @Piece.checked w piece write n = true

end M0.Runtime.Reloc.Family.Queries
