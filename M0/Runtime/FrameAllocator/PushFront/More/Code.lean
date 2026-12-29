import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.PushFront.Code

/-! The occupied-list path reads the old head's predecessor, then
replaces both its predecessor and the list's head. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL M0.Bare M0.Early

def priorPC := entry+70
def headPC := entry+32
def editPC := entry+36
def priorRow := rv_row% KA.allocatorSnapshot [priorPC]
def move := rv_sites% KA.allocatorSnapshot [priorPC+2,priorPC+6]
def replace := rv_sites% KA.allocatorSnapshot [headPC,editPC]
def editRow := rv_row% KA.allocatorSnapshot [editPC]
def joinRows := rv_sites% KA.allocatorSnapshot [editPC+2,editPC+4]
def extra := [(priorPC,priorRow)] ++ code move ++ [(editPC,editRow)] ++ code joinRows
def rows := headRows ++ tagRows true ++ extra ++ code replace ++ linkRows ++ code (count ++ pop)

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushFront.More
