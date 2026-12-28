import M0.Runtime.Geometry.Search.Complete

/-! Execute the complete normalizer loop on an unsorted input with
overlapping reservations and an uncovered gap. Check independent expected
rows, the source array, the caller's gp and the final copy arguments. -/
namespace Tests.M0.Normalize

open MachCSL _root_.M0 _root_.M0.Bare _root_.M0.Early _root_.M0.Regions.Normalize
open _root_.M0.Runtime.Geometry.Normalize

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private def dirty : Bytes := fun _ => 0xa5

private def check (rows expected : List Region) (top : Nat) : Bool :=
  let dst := emitAll 0 (count dirty 0) rows
  let r := liveRegs rows.length (fun _ => 0x2468) (word top)
  match Early.run afterCopy ⟨r,Merge.work dirty dst⟩ (Search.sites rows top) with
  | some (pc,⟨q,[tmp,src]⟩) =>
    pc == Copy.entry && Merge.check q && q.get 3 == 0x2468 &&
    Merge.contents tmp.bytes expected && tmp.bytes 0x2fff == 0xa5 &&
    (List.range rows.length).all fun i =>
      if h : i < rows.length then rows[i].check src.bytes (i * 24) else false
  | _ => false

-- The third record wins the overlap. Its four consecutive intervals
-- merge before the gap, which must receive tag 1 instead of 255.
example : check
    [span 0x3000 0x5000 6,span 0x1000 0x4000 8,span 0x2000 0x6000 5,span 0x8000 0x9000 7]
    [span 0 0x1000 1,span 0x1000 0x2000 8,span 0x2000 0x6000 5,
     span 0x6000 0x8000 1,span 0x8000 0x9000 7] 0x9000 = true := by
  kernel_rfl

-- No suffix remains after the first hit in a singleton source.
example : check [span 0 0x7000 8] [span 0 0x7000 8] 0x7000 = true := by kernel_rfl

-- Duplicate cuts, an actual maximum byte tag and an endpoint equal to the
-- exhausted-row sentinel must still allow the last iteration to finish.
example : check
    [span 0 0xffffffffffffffff 255,span 0x2000 0x3000 255,span 0x2000 0x3000 8]
    [span 0 0x2000 255,span 0x2000 0x3000 8,span 0x3000 0xffffffffffffffff 255]
    0xffffffffffffffff = true := by
  kernel_rfl

end Tests.M0.Normalize
