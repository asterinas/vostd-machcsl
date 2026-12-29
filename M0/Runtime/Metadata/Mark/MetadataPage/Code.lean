import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Mark.Start.Code
import M0.Runtime.Metadata.Construct.Code
import M0.Runtime.Metadata.SegmentCall
import M0.Runtime.Metadata.ReturnMeta.Code

/-! The final constructor covers the backing descriptor pages.
The preceding allocator sweep deliberately skipped this range. -/
namespace M0.Runtime.Metadata.Mark.MetadataPage
open MachCSL M0.Early

abbrev entry := Start.exitPC
def callPC := rv_next% entry [2]
def exitPC := rv_next% callPC [3]

def loads := rv_sites% KA.metadataSnapshot [entry,callPC]
def invoke := rv_sites% KA.metadataSnapshot [callPC,exitPC]
def sites := loads ++ invoke
def rows := Early.code sites ++ Construct.rowsAt .metaPage

theorem size : rows.length = 112 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def fullRows := rows ++ ReturnMeta.rows

theorem fullSize : fullRows.length = 131 ∧ (fullRows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Mark.MetadataPage
