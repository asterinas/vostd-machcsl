import M0.Code.PoolLocalTakeImage
import M0.Runtime.Kspace.Pool.Miss.Return.Spec
import M0.Runtime.Kspace.Pool.Miss.Return.Restore

/-! The two success-tag instructions rejoin the existing return
sequence. The payload is copied before restoring the previous s3. -/
namespace M0.Runtime.Kspace.Pool.LocalReturn
open MachCSL M0.Early Metadata Iris

def successPC := rv_pc% KA.localAllocChunk [139]
def entry (success : Bool) := if success then successPC else Miss.Return.entry
def successTag := rv_sites% KA.poolLocalTakeSnapshot [successPC,rv_pc% KA.localAllocChunk [141]]
def extra := code successTag
def payload := rv_sites% KA.poolMissSnapshot [rv_pc% KA.localAllocChunk [160],Miss.Return.popPC]
def tag (success : Bool) := if success then successTag ++ payload else Miss.Return.empty
def sites (success : Bool) := tag success ++ Miss.Return.pop
def rows (success : Bool) := code (sites success)

theorem size : extra.length = 2 ∧ ((extra ++ Miss.Return.rows).map Prod.fst).Nodup :=
  by decide +kernel

structure Ready (s : State) (r : RegMap) : Prop where
  sp : s.regs.get 2 = r.get 2 + Miss.frameShift
  saved : Callee.Frame.Saved Miss.Frame.frameSize (r.get 2 + Miss.frameShift) r s.mem

abbrev Post := ChunkReturn.Post

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (success : Bool) (s : State) (r : RegMap) : Binary.Contract GF :=
  Borrow.Segment.contract cpu (entry success) (jumpPc (r.get 1)) (sites success) s (Post success s r)

end M0.Runtime.Kspace.Pool.LocalReturn
