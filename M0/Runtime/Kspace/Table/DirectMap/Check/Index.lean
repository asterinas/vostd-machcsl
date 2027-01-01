import M0.Runtime.Kspace.Table.DirectMap.Check.Spec
import M0.Runtime.Kspace.Table.Cursor.Child.Index

/-! Relate the shift and mask instructions to the index in one
512-entry PTE page at the selected level. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL

theorem indexLevel (page : Page) (v : PAddr) :
    shiftedLevel page v &&& 511 = Table.Enter.ord (v.toNat / page.width % 512) := by
  cases page with
  | base => exact Cursor.Child.indexAt 12 v
  | large n =>
    cases n with
    | second => exact Cursor.Child.indexAt 21 v
    | third => exact Cursor.Child.indexAt 30 v
    | fourth => exact Cursor.Child.indexAt 39 v

end M0.Runtime.Kspace.Table.DirectMap.Check
