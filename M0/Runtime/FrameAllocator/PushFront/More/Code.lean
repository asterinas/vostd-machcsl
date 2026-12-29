import M0.Runtime.FrameAllocator.PushFront.Code

/-! The occupied-list path reads the old head's predecessor, then
replaces both its predecessor and the list's head. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL M0.Bare M0.Early

def priorPC := entry+70
def headPC := entry+32
def editPC := entry+36
def priorRow := rv_row% window [priorPC]
def move := rv_sites% window [priorPC+2,priorPC+6]
def replace := rv_sites% window [headPC,editPC]
def editRow := rv_row% window [editPC]
def joinRows := rv_sites% window [editPC+2,editPC+4]
def extra := [(priorPC,priorRow)] ++ code move ++ [(editPC,editRow)] ++ code joinRows
def rows := headRows ++ tagRows true ++ extra ++ code replace ++ linkRows ++ code (count ++ pop)

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushFront.More
