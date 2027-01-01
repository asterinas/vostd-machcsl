import M0.Certificates.Family.Queries.SkipEnter.Properties.Link
import M0.Certificates.Family.Queries.SkipProperty.Args

/-! At a call from the boot argument reader, the descriptor is supplied
by Args.data. The stack proof needs only an aligned interval and two
writable cursor words. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipReturn (lower)

/-- The iterator owns its stack frame and the two words of its cursor.
The gap between them may belong to another client. -/
theorem capacitySplit [Stack.Window] {top point : Nat}
    (allowed : ∀ i, i < top+16 ∨ point ≤ i ∧ i < point+16 → d.writable i = true)
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ Stack.size) :
    Function.Capacity d (lower (Stack.addr top)) (Stack.addr point) depth ∧
    Storage d (lower (Stack.addr top)) (Stack.addr point) ∧
    Frames d (Stack.addr point) (lower (Stack.addr top)) depth := by
  have region : Room d top point (depth+1) :=
    ⟨⟨al,ptr,by omega,by omega,by omega,by omega,fun i _ lt => allowed i (by omega)⟩,
      room,fun i _ lt => allowed i (by omega)⟩
  have root := region.bounds.ready below (fun i _ lt => allowed i (by omega))
  exact ⟨Function.Capacity.child root,region.frames root.frame⟩

theorem capacityBelow [Stack.Window] {top point high : Nat} (hi : high ≤ Stack.size)
    (allowed : ∀ i < high, d.writable i = true)
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ high) :
    Function.Capacity d (lower (Stack.addr top)) (Stack.addr point) depth ∧
    Storage d (lower (Stack.addr top)) (Stack.addr point) ∧
    Frames d (Stack.addr point) (lower (Stack.addr top)) depth := by
  exact capacitySplit (fun i h => allowed i (by omega)) al ptr room below (by omega)

local instance : Stack.Window := .whole

theorem argsCapacity {top point : Nat} (img : Image) (dt : File)
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ 0xce70) :
    Function.Capacity (Reloc.Args.data img dt) (lower (Stack.addr top)) (Stack.addr point) depth ∧
    Storage (Reloc.Args.data img dt) (lower (Stack.addr top)) (Stack.addr point) ∧
    Frames (Reloc.Args.data img dt) (Stack.addr point) (lower (Stack.addr top)) depth := by
  have allowed (i : Nat) (bound : i < 0xce70) : (Reloc.Args.data img dt).writable i = true := by
    simp only [Reloc.Args.data,Reloc.Args.writable,decide_eq_true bound,Bool.true_or]
  exact capacityBelow (by decide +kernel) allowed al ptr room below fits

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
