import M0.Code.PoolReturnImage
import M0.Runtime.Kspace.Pool.Miss.Return.Restore
import M0.Runtime.Kspace.Pool.GlobalCall.Spec

/-! Two exits from the search and pop function share a restore block.
The success entry follows the descriptor-drop call. The failure entry
comes directly from the exhausted search. -/
namespace M0.Runtime.Kspace.Pool.GlobalReturn
open MachCSL M0.Early Metadata Iris

def successPC := rv_pc% KA.globalAllocChunk [139]
def emptyPC := rv_pc% KA.globalAllocChunk [159]
def movePC := rv_pc% KA.globalAllocChunk [160]
def popPC := rv_pc% KA.globalAllocChunk [161]
def entry (success : Bool) := if success then successPC else emptyPC
def exitPC := GlobalCall.returnPC

def successTag := rv_sites% KA.poolReturnSnapshot [successPC,rv_pc% KA.globalAllocChunk [141]]
def emptyTag := rv_sites% KA.poolGlobalSnapshot [emptyPC,movePC]
def payload := rv_sites% KA.poolGlobalSnapshot [movePC,popPC]
def pop := rv_sites% KA.poolGlobalSnapshot [popPC,rv_pc% KA.globalAllocChunk [176]]
def tag (success : Bool) := (if success then successTag else emptyTag) ++ payload
def sites (success : Bool) := tag success ++ pop
def rows (success : Bool) := code (sites success)
def allSites := successTag ++ emptyTag ++ payload ++ pop
def allRows := code allSites

theorem size : allRows.length = 19 ∧ (allRows.map Prod.fst).Nodup := by decide +kernel

structure Ready (s : State) (r : RegMap) : Prop where
  sp : s.regs.get 2 = r.get 2 + Miss.frameShift
  saved : Callee.Frame.Saved Miss.Frame.frameSize (r.get 2 + Miss.frameShift) r s.mem
  ret : r.get 1 = GlobalCall.returnPC

abbrev Post := ChunkReturn.Post

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (success : Bool) (s : State) (r : RegMap) : Binary.Contract GF :=
  Borrow.Segment.contract cpu (entry success) exitPC (sites success) s (Post success s r)

end M0.Runtime.Kspace.Pool.GlobalReturn
