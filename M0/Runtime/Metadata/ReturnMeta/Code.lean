import M0.Code.MetadataImage
import M0.Runtime.Metadata.Scan.Code

/-! The success return of frame::meta::init. The result is the
physical segment covering the descriptor array. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL M0.Early

def entry : PAddr := KA.frameMeta + 0x658
def popPC := entry + 10
def exitPC := KA.ostdInit + 0xe6

def sites := rv_sites% KA.metadataSnapshot [entry,entry+40]
def rows := Early.code sites

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ReturnMeta
