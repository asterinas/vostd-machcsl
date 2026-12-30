import M0.Certificates.Family.Queries.SkipEnter.Properties.Space

/-! Discharge every parser frame from one contiguous interval. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipReturn (lower)
open SkipProperty (Area str)

variable {top point : Nat}

theorem Room.area (h : Room d top point (depth+1))
    (frame : SkipTail.Frame d (Stack.addr (top-80)) (Stack.addr point)) :
    Area d (Stack.addr (top-80)) (Stack.addr point) := by
  have lo := h.capacity
  have hi := h.bounds.high
  have al := h.bounds.align
  have low := h.bounds.below
  have ptr := h.bounds.aligned
  have fit := h.bounds.fits
  have x : SkipProperty.frame (Stack.addr (top-80)) = Stack.addr (top-144) := by
    change Stack.addr (top-80) + (-BitVec.ofNat 64 64) = _
    rw [Stack.minus (by omega),Nat.sub_sub]
  have y : SkipProperty.dst (Stack.addr (top-80)) = Stack.addr (top-72) := by
    change Stack.addr (top-80) + BitVec.ofNat 64 8 = _
    rw [Stack.plus,show top-80+8 = top-72 by omega]
  have z := str_eq (top := top) (by omega)
  refine ⟨frame,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [x]
    exact writeAt (base := top-144) (k := 56) h (by omega) (by omega) (by omega)
  · rw [x]
    exact writeAt (base := top-144) (k := 48) h (by omega) (by omega) (by omega)
  · rw [x]
    exact writeAt (base := top-144) (k := 40) h (by omega) (by omega) (by omega)
  · rw [x]
    exact writeAt (base := top-144) (k := 32) h (by omega) (by omega) (by omega)
  · rw [z]
    exact writeAt (base := top-176) (k := 24) h (by omega) (by omega) (by omega)
  · rw [y]
    exact writeAt (base := top-72) (k := 0) h (by omega) (by omega) (by omega)
  · rw [y]
    exact writeAt (base := top-72) (k := 8) h (by omega) (by omega) (by omega)
  · rw [y]
    exact writeAt (base := top-72) (k := 16) h (by omega) (by omega) (by omega)
  · rw [y]
    exact writeAt (base := top-72) (k := 24) h (by omega) (by omega) (by omega)
  · rw [x,y,z,
      show offset (Stack.addr (top-144)+56) = (top-144)+56 from address (top-144) 56 (by omega) (by omega),
      show offset (Stack.addr (top-144)+48) = (top-144)+48 from address (top-144) 48 (by omega) (by omega),
      show offset (Stack.addr (top-144)+40) = (top-144)+40 from address (top-144) 40 (by omega) (by omega),
      show offset (Stack.addr (top-144)+32) = (top-144)+32 from address (top-144) 32 (by omega) (by omega),
      show offset (Stack.addr (top-176)+24) = (top-176)+24 from address (top-176) 24 (by omega) (by omega),
      show offset (Stack.addr (top-72)+0) = (top-72)+0 from address (top-72) 0 (by omega) (by omega)]
    omega
  · rw [y,
      show offset (Stack.addr (top-72)+0) = (top-72)+0 from address (top-72) 0 (by omega) (by omega),
      show offset (Stack.addr (top-72)+8) = (top-72)+8 from address (top-72) 8 (by omega) (by omega),
      show offset (Stack.addr (top-72)+16) = (top-72)+16 from address (top-72) 16 (by omega) (by omega),
      show offset (Stack.addr (top-72)+24) = (top-72)+24 from address (top-72) 24 (by omega) (by omega),
      show offset (Stack.addr (top-80)+40) = (top-80)+40 from address (top-80) 40 (by omega) (by omega)]
    omega
  · rw [show offset (Stack.addr (top-80)+40) = (top-80)+40 from address (top-80) 40 (by omega) (by omega),
      show offset (Stack.addr point+0) = point+0 from address point 0 ptr (by omega)]
    omega
  rw [show offset (Stack.addr point+0) = point+0 from address point 0 ptr (by omega),
      show offset (Stack.addr point+8) = point+8 from address point 8 (by omega) fit]

theorem Room.frames (h : Room d top point depth)
    (frame : SkipTail.Frame d (Stack.addr top) (Stack.addr point)) :
    Frames d (Stack.addr point) (Stack.addr top) depth := by
  induction depth generalizing top with
  | zero => trivial
  | succ depth ih =>
    have lo := h.capacity
    have eq : lower (Stack.addr top) = Stack.addr (top-80) := Stack.minus (n := 80) (by omega)
    have base := (layer h.bounds).frameAt frame
    rw [eq] at base
    rw [Frames,eq]
    exact ⟨⟨h.area base,h.buffer⟩,ih h.down base⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
