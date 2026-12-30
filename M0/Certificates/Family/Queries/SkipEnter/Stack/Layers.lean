import M0.Certificates.Family.Queries.SkipEnter.Stack.Window

/-! One live child slot uses the top eighty stack bytes. Its temporary
validator frame lies immediately below that slot. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Writable addr)
open SkipReturn (Clear Layer Space lower)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable [Stack.Window] {d : Data} {top point depth k : Nat} {sp cur : PAddr}

private theorem below (h : Bounds d top point (depth+1)) {n : Nat}
    (al : (n+k)%8 = 0) (lo : top-176 ≤ n+k) (hi : n+k+8 ≤ top) :
    Writable d (Stack.addr n + addr k) 8 := by
  have high := h.high
  apply writable _ _ al (by omega)
  intro x low up
  exact h.writable x (by omega) (by omega)

theorem frameAt (h : Bounds d top point (depth+1)) : Frame d (Stack.addr (top-80)) := by
  have lo := h.room
  have al := h.align
  constructor
  · exact below (n := top-80) (k := 72) h (by omega) (by omega) (by omega)
  · exact below (n := top-80) (k := 64) h (by omega) (by omega) (by omega)
  · exact below (n := top-80) (k := 56) h (by omega) (by omega) (by omega)
  · exact below (n := top-80) (k := 48) h (by omega) (by omega) (by omega)
  · exact below (n := top-80) (k := 40) h (by omega) (by omega) (by omega)
  exact narrow (below (n := top-80) (k := 8) h (by omega) (by omega) (by omega))

theorem areaAt (h : Bounds d top point (depth+1)) : Validate.Area d (Stack.addr (top-80)) := by
  have lo := h.room
  have al := h.align
  have hi := h.high
  have eq : Validate.base (Stack.addr (top-80)) = Stack.addr (top-176) := by
    change Stack.addr (top-80) + (-BitVec.ofNat 64 96) = _
    rw [Stack.minus (by omega),Nat.sub_sub]
  have off : offset (Stack.addr (top-176)) = top-176 :=
    (Stack.slot (top-176) (by omega) (by omega)).index
  have atSp := offsets (top := top-80) (by omega) (by omega)
  constructor
  · intro k
    rw [eq]
    exact below (n := top-176) (k := 8*k.val) h (by omega) (by omega) (by omega)
  · intro k
    rw [eq,off]
    exact address (top-176) (8*k.val) (by omega) (by omega)
  · rw [show Stack.addr (top-80)+8+(0:PAddr) = Stack.addr (top-80)+8 from BitVec.add_zero _]
    exact below (n := top-80) (k := 8) h (by omega) (by omega) (by omega)
  · rw [BitVec.add_assoc,show (8:PAddr)+8 = 16 by decide]
    exact below (n := top-80) (k := 16) h (by omega) (by omega) (by omega)
  · rw [BitVec.add_assoc,show (8:PAddr)+16 = 24 by decide]
    exact below (n := top-80) (k := 24) h (by omega) (by omega) (by omega)
  · rw [eq,off,atSp.tag]
    omega
  · rw [atSp.tag,atSp.ptr]
  · rw [atSp.ptr,atSp.size]
  · rw [atSp.size,atSp.s3]
    omega

theorem layer (h : Bounds d top point (depth+1)) : Layer d (Stack.addr top) (Stack.addr point) := by
  have lo := h.room
  have al := h.align
  have hi := h.high
  have off := offsets (top := top-80) (by omega) (by omega)
  have eq : lower (Stack.addr top) = Stack.addr (top-80) := Stack.minus (n := 80) (by omega)
  have parent : offset (Stack.addr top+40) = top+40 := address _ 40 (by omega) hi
  have low := h.below
  constructor
  all_goals rw [eq]
  · exact frameAt h
  · exact off.order
  · exact off.layout h.aligned h.fits (by omega)
  · exact areaAt h
  rw [parent,off.ra]
  omega

theorem Bounds.space (h : Bounds d top point depth) :
    Space d (Stack.addr top) (Stack.addr point) depth := by
  induction depth generalizing top with
  | zero => trivial
  | succ depth ih =>
    have lo := h.room
    have eq : lower (Stack.addr top) = Stack.addr (top-80) := Stack.minus (n := 80) (by omega)
    exact ⟨layer h,eq.symm ▸ ih h.down⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter
