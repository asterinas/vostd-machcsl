import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Scan.Code

/-! The success return of frame::meta::init. The result is the
physical segment covering the descriptor array. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL M0.Early

def entry : PAddr := rv_pc% KA.frameMeta [551]
def popPC := rv_next% entry [4]
def exitPC := rv_pc% KA.ostdInit [69]

def sites := rv_sites% KA.metadataSnapshot [entry,rv_next% entry [19]]
def rows := Early.code sites

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ReturnMeta
