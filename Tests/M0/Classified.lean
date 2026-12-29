import M0.Runtime.Metadata.Mark.Complete
import M0.Runtime.Metadata.Borrow.Mapping.Link

/-! Boundary checks for frame classification and for installing a
descriptor leaf slot across the two Sv48 table boundaries. -/
namespace Tests.M0.Classified
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.Metadata.Borrow
open Mark (role)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private def machine : BootConfig :=
  {bootConfig with harts := 4, ram := ⟨0x80001000,0x7fff000⟩, firmwareBytes := 0x1ff000}
private def cursors := Mapping.remaining machine

-- A shifted RAM base leaves one tracked page below RAM. Four harts
-- reserve four AP pages. The next three page-table pages share the
-- consumed pool with the descriptors, which have their own vtable.
example : [0x80000000,0x80001000,0x80200000,0x80290000,0x80294000,
    0x80493000,0x80494000,0x80496000,0x80497000,0x87e00000,0x87e02000].map
      (role machine cursors) =
    [some .reserved,none,some .kernel,some .early,some .metaPage,
      some .metaPage,some .early,some .early,none,some .unusable,none] := by
  kernel_rfl

-- Apply the actual postcondition to one page on either side of a
-- boundary. This also checks the public vtable and whole-page views.
example {m : Memory} (h : Mark.Classified machine cursors m) :
    Fill.OwnedAt machine m 0x80493000 SegmentKind.metaPage.vtable ∧
    Fill.Owned machine m 0x80494000 ∧ Mark.Unclaimed machine cursors 0x80497000 := by
  have atFrame : ∀ a ∈ [0x80493000,0x80494000,0x80497000], Slot.Frame machine a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl | rfl) <;> constructor <;> decide +kernel
  exact ⟨(h.owned (atFrame _ (by simp)) .metaPage).mpr (by kernel_rfl),
    (h.owned (atFrame _ (by simp)) .early).mpr (by kernel_rfl),
    (h.usable (atFrame _ (by simp))).mp (by kernel_rfl)⟩

private def va : PAddr := 0xffffe0003ffff000
private def installed := Tree.putValue (Tree.empty 0x80494000) (Tree.empty 0x80495000)
  (Tree.blank 0x80496000) va 0x20124ce7

example :
    ([va-4096,va,va+4096].map (Tree.lookup installed),
      [va,va-4096,va-0x200000,va+4096].map (Tree.cost installed)) =
    ([0,0x20124ce7,0],[0,0,1,2]) := by kernel_rfl

end Tests.M0.Classified
