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


/-- Either order of the two-word cursor and the four-word result is
safe, provided both lie above the parser's scratch frame. -/
theorem Scratch.area (h : Scratch d top) {out : Nat} {abi : SkipProperty.ABI}
    (frame : SkipTail.Frame d (Stack.addr top) (Stack.addr point))
    (y : abi.out = Stack.addr out) (alOut : out % 8 = 0)
    (loOut : top ≤ out) (hiOut : out+40 ≤ Stack.size)
    (ptr : point % 8 = 0) (low : top ≤ point) (fit : point+16 ≤ Stack.size)
    (apart : out+32 ≤ point ∨ point+16 ≤ out)
    (store : ∀ i, out ≤ i → i < out+32 → d.writable i = true) :
    Area d (Stack.addr top) (Stack.addr point) abi := by
  have lo := h.capacity
  have hi := h.high
  have al := h.align
  have x : SkipProperty.frame (Stack.addr top) = Stack.addr (top-64) :=
    Stack.minus (n := 64) (by omega)
  have target (k : Nat) (ak : (out+k)%8 = 0) (hk : k+8 ≤ 32) :
      Writable d (Stack.addr out + addr k) 8 := by
    apply writable _ _ ak (by omega)
    intro i l r
    exact store i (by omega) (by omega)
  have z := str_eq (top := top) (by omega)
  refine ⟨frame,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [x]
    exact Scratch.writeAt (base := top-64) (k := 56) h (by omega) (by omega) (by omega)
  · rw [x]
    exact Scratch.writeAt (base := top-64) (k := 48) h (by omega) (by omega) (by omega)
  · rw [x]
    exact Scratch.writeAt (base := top-64) (k := 40) h (by omega) (by omega) (by omega)
  · rw [x]
    exact Scratch.writeAt (base := top-64) (k := 32) h (by omega) (by omega) (by omega)
  · rw [z]
    exact Scratch.writeAt (base := top-96) (k := 24) h (by omega) (by omega) (by omega)
  · rw [y]
    exact target 0 (by omega) (by omega)
  · rw [y]
    exact target 8 (by omega) (by omega)
  · rw [y]
    exact target 16 (by omega) (by omega)
  · rw [y]
    exact target 24 (by omega) (by omega)
  · rw [x,y,z,
      show offset (Stack.addr (top-64)+56) = (top-64)+56 from address (top-64) 56 (by omega) (by omega),
      show offset (Stack.addr (top-64)+48) = (top-64)+48 from address (top-64) 48 (by omega) (by omega),
      show offset (Stack.addr (top-64)+40) = (top-64)+40 from address (top-64) 40 (by omega) (by omega),
      show offset (Stack.addr (top-64)+32) = (top-64)+32 from address (top-64) 32 (by omega) (by omega),
      show offset (Stack.addr (top-96)+24) = (top-96)+24 from address (top-96) 24 (by omega) (by omega),
      show offset (Stack.addr out+0) = out+0 from address out 0 (by omega) (by omega)]
    omega
  · rw [y,
      show offset (Stack.addr out+0) = out+0 from address out 0 (by omega) (by omega),
      show offset (Stack.addr out+8) = out+8 from address out 8 (by omega) (by omega),
      show offset (Stack.addr out+16) = out+16 from address out 16 (by omega) (by omega),
      show offset (Stack.addr out+24) = out+24 from address out 24 (by omega) (by omega),
      show offset (Stack.addr out+32) = out+32 from address out 32 (by omega) (by omega)]
    omega
  · rw [x,show offset (Stack.addr (top-64)+56) = (top-64)+56 from address (top-64) 56 (by omega) (by omega),
      show offset (Stack.addr point+0) = point+0 from address point 0 ptr (by omega)]
    omega
  · rw [y,
      show offset (Stack.addr out+24) = out+24 from address out 24 (by omega) (by omega),
      show offset (Stack.addr out+0) = out+0 from address out 0 (by omega) (by omega),
      show offset (Stack.addr point+0) = point+0 from address point 0 ptr (by omega),
      show offset (Stack.addr point+8) = point+8 from address point 8 (by omega) fit]
    omega
  rw [show offset (Stack.addr point+0) = point+0 from address point 0 ptr (by omega),
      show offset (Stack.addr point+8) = point+8 from address point 8 (by omega) fit]

theorem Room.area (h : Room d top point (depth+1))
    (frame : SkipTail.Frame d (Stack.addr (top-80)) (Stack.addr point)) :
    Area d (Stack.addr (top-80)) (Stack.addr point) := by
  have lo := h.capacity
  have hi := h.bounds.high
  have al := h.bounds.align
  have low := h.bounds.below
  have y : SkipProperty.dst (Stack.addr (top-80)) = Stack.addr (top-72) := by
    change Stack.addr (top-80) + BitVec.ofNat 64 8 = _
    rw [Stack.plus,show top-80+8 = top-72 by omega]
  refine h.scratch.area frame y (by omega) (by omega) (by omega)
    h.bounds.aligned (by omega) h.bounds.fits (.inl (by omega)) ?_
  intro i l r
  exact h.write i (by omega) (by omega)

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
    exact ⟨⟨h.area base,h.scratch.buffer⟩,ih h.down base⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
