import M0.Runtime.Metadata.Mark.Start.Code
import M0.Runtime.Metadata.Construct.Code
import M0.Runtime.Metadata.SegmentCall
import M0.Runtime.Metadata.ReturnMeta.Code

/-! The final constructor covers the backing descriptor pages.
The preceding allocator sweep deliberately skipped this range. -/
namespace M0.Runtime.Metadata.Mark.MetadataPage
open MachCSL M0.Early

abbrev entry := Start.exitPC
def callPC := entry + 4
def exitPC := callPC + 10

def window : Binary.Snapshot :=
  [⟨entry.toNat,16,0x4503668080e7fffe909708a8764275a2⟩]

def loads := rv_sites% window [entry,callPC]
def invoke := rv_sites% window [callPC,exitPC]
def sites := loads ++ invoke
def rows := Early.code sites ++ Construct.rowsAt .metaPage

theorem size : rows.length = 112 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def fullRows := rows ++ ReturnMeta.rows

theorem fullSize : fullRows.length = 131 ∧ (fullRows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Mark.MetadataPage
