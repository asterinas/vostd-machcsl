import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.PushFront.Code

/-! The occupied-list path reads the old head's predecessor, then
replaces both its predecessor and the list's head. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL M0.Bare M0.Early

def priorPC := rv_next% entry [29]
def headPC := rv_next% entry [14]
def editPC := rv_next% entry [16]
def priorRow := rv_row% KA.allocatorSnapshot [priorPC]
def move := rv_sites% KA.allocatorSnapshot [rv_next% priorPC [1],rv_next% priorPC [3]]
def replace := rv_sites% KA.allocatorSnapshot [headPC,editPC]
def editRow := rv_row% KA.allocatorSnapshot [editPC]
def joinRows := rv_sites% KA.allocatorSnapshot [rv_next% editPC [1],rv_next% editPC [2]]
def extra := [(priorPC,priorRow)] ++ code move ++ [(editPC,editRow)] ++ code joinRows
def rows := headRows ++ tagRows true ++ extra ++ code replace ++ linkRows ++ code (count ++ pop)

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushFront.More
