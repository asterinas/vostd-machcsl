import M0.Certificates.Family.Queries.SkipEnter.Properties.Levels
import M0.Certificates.Family.Queries.SkipEnter.Stack.Root
import M0.Certificates.Family.Queries.SkipReturn.Protect

/-! The parser temporarily uses 64 bytes for NodeProperty::parse, 32
for str_at_offset and 96 for its validator. The node itself occupies
80 bytes per level. Sibling properties reuse the same temporary area. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipReturn (lower)
open SkipProperty (Area str)

variable {top point : Nat}

structure Storage (d : Data) (sp cur : PAddr) : Prop where
  area : Area d sp cur
  buffer : Validate.Buffer d (str sp) (str sp) (str sp+24)

def Frames (d : Data) (cur : PAddr) : PAddr → Nat → Prop
  | _,0 => True
  | sp,n+1 => Storage d (lower sp) cur ∧ Frames d cur (lower sp) n

structure Room (d : Data) (top point depth : Nat) : Prop where
  bounds : Bounds d top point depth
  capacity : 80*depth + 192 ≤ top
  write : ∀ i, top-(80*depth+192) ≤ i → i < top → d.writable i = true

theorem Room.down (h : Room d top point (depth+1)) : Room d (top-80) point depth := by
  have lo := h.capacity
  refine ⟨h.bounds.down,by omega,?_⟩
  intro i left right
  exact h.write i (by omega) (by omega)


/-- Scratch storage of a property call, independent of its caller. -/
structure Scratch (d : Data) (top : Nat) : Prop where
  align : top % 8 = 0
  capacity : 192 ≤ top
  high : top ≤ Stack.size
  write : ∀ i, top-192 ≤ i → i < top → d.writable i = true

theorem Room.scratch (h : Room d top point (depth+1)) : Scratch d (top-80) := by
  have lo := h.capacity
  have hi := h.bounds.high
  have al := h.bounds.align
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i left right
  exact h.write i (by omega) (by omega)

theorem Scratch.writeAt (h : Scratch d top) {base : Nat}
    (al : (base+k)%8 = 0) (lo : top-192 ≤ base+k) (hi : base+k+8 ≤ top) :
    Writable d (Stack.addr base + addr k) 8 := by
  have high := h.high
  apply writable _ _ al (by omega)
  intro x low up
  exact h.write x (by omega) (by omega)

theorem str_eq (lo : 192 ≤ top) :
    str (Stack.addr top) = Stack.addr (top-96) := by
  unfold str SkipProperty.frame
  rw [show Stack.addr top + (-64) = Stack.addr (top-64)
        from Stack.minus (n := 64) (by omega),
      show Stack.addr (top-64) + (-32) = Stack.addr (top-64-32)
        from Stack.minus (n := 32) (by omega)]
  rw [Nat.sub_sub]

theorem Scratch.buffer (h : Scratch d top) :
    Validate.Buffer d (str (Stack.addr top)) (str (Stack.addr top))
      (str (Stack.addr top)+24) := by
  have lo := h.capacity
  have hi := h.high
  have al := h.align
  rw [str_eq (by omega)]
  have eq : Validate.base (Stack.addr (top-96)) = Stack.addr (top-192) := by
    change Stack.addr (top-96) + (-BitVec.ofNat 64 96) = _
    rw [Stack.minus (by omega),Nat.sub_sub]
  have off : offset (Stack.addr (top-192)) = top-192 :=
    (Stack.slot (top-192) (by omega) (by omega)).index
  have dst : offset (Stack.addr (top-96)) = top-96 :=
    (Stack.slot (top-96) (by omega) (by omega)).index
  have a := offsets (top := top-96) (by omega) (by omega)
  constructor
  · intro ix
    rw [eq]
    exact Scratch.writeAt (base := top-192) (k := 8 * ix.val) h (by omega) (by omega) (by omega)
  · intro ix
    rw [eq,off]
    exact address (top-192) (8 * ix.val) (by omega) (by omega)
  · exact Scratch.writeAt (base := top-96) (k := 0) h (by omega) (by omega) (by omega)
  · exact Scratch.writeAt (base := top-96) (k := 8) h (by omega) (by omega) (by omega)
  · exact Scratch.writeAt (base := top-96) (k := 16) h (by omega) (by omega) (by omega)
  · rw [eq,off,dst]
    omega
  · rw [dst,a.tag]
  · rw [a.tag,a.ptr]
  rw [a.ptr,a.size]

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
