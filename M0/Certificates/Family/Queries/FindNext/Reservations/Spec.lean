import M0.Certificates.Family.Queries.FindNext.Reservations.Resume
import M0.Certificates.Family.Queries.FindNext.Initrd.Proof

/-! Three finite pieces surround two complete unbounded sibling lists.
The initial reservation iterator, direct root search, alias retry and
final transition into region collection use the original reserve ABI. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot)
open Pattern (Arg Params Fact)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

local instance activeReserveSpec : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k limit depth stop m n : Nat}
  {s u : Model} {t q : Cut} {a : SiteInfo} {p : Params} {xs ys : Cells}

open Success (Stage)

def resumed (stage : Stage) (a : SiteInfo) : Piece :=
  ⟨resume a stage.shelf,stage.final,stage.buckets,none⟩

structure Path where
  opening : Opening
  retry : Stage
  finish : Stage

/-- The reservation-map start and remaining file size are independent
of the root structure offset and length. -/
def parameters (dt : File) (room : Nat) :=
  let pos := Fdt.word dt 16
  Pattern.parameters dt pos ((Fdt.word dt 12-512)/8*8) (dt.size-pos-room) 0 0 0 0 0

def Path.checked (path : Path) :=
  RootFields.clear direct path.retry.shelf && RootFields.clear aliases path.finish.shelf &&
    path.opening.piece.checked deepWrite path.opening.blocks &&
    (resumed path.retry direct).checked deepWrite path.retry.blocks &&
    (resumed path.finish aliases).checked deepWrite path.finish.blocks

def Path.accepts (path : Path) (img : Image) (dt : File) (mask : Mask) (p : Params) (body : Nat) : Bool :=
  let d := Discover.data img dt
  let x := path.opening
  let limit := Opening.limit dt
  Pattern.ISA.same (Reserve.start dt) (x.start.cut p) && x.piece.accepts p mask d &&
    (decide (x.final.pc = RootFields.Padding.enter) &&
      RootFields.Padding.fits (x.final.state.eval p) direct body limit) &&
    Success.holds path.retry.shelf direct p (x.final.state.eval p).cells true (subst Regs.init) &&
    usable path.retry.shelf p && (resumed path.retry direct).accepts p mask d &&
    (decide (path.retry.final.pc = RootFields.Padding.enter) &&
      RootFields.Padding.fits (path.retry.final.state.eval p) aliases body limit) &&
    Success.holds path.finish.shelf aliases p (path.retry.final.state.eval p).cells false &&
    usable path.finish.shelf p && (resumed path.finish aliases).accepts p mask d &&
    Reserve.empty (path.finish.final.cut p)

/-- The route is structural. Only the root parser, comparison
observations, the lookup epilogues and the caller use fixed pieces. -/
structure Walk (a : SiteInfo) (img : Image) (dt : File) (mask : Mask) (limit first : Nat) : Prop where
  fits : Fits a img dt limit
  room : 8 ≤ limit
  ends : ∃ k stop depth, Chain a img dt mask limit first k stop depth ∧
    SkipTail.Tail dt mask (stop+4) (limit-8) .endNode

theorem directSpace : RootFields.Space (Discover.data img dt) direct := by
  check_root_space (simp only [Discover.data])

theorem aliasSpace : RootFields.Space (Discover.data img dt) aliases := by
  check_root_space (simp only [Discover.data])

theorem directFrame : Frame direct img dt := by
  refine ⟨?_,?_⟩
  · unfold Scope
    decide +kernel
  constructor <;> unfold SkipTail.Writable <;> exact of_decide_eq_true (by kernel_rfl)

theorem aliasesFrame : Frame aliases img dt := by
  refine ⟨?_,?_⟩
  · unfold Scope
    decide +kernel
  constructor <;> unfold SkipTail.Writable <;> exact of_decide_eq_true (by kernel_rfl)

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
