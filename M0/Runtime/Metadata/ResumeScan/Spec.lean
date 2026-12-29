import M0.Runtime.Metadata.ResumeScan.Code
import M0.Runtime.Metadata.Scan.Spec

/-! A successful constructor preserves the constants, the side
already visited and the pending right candidate. Finishing a scan
of the high pool uses a distinct branch when that pool was empty. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early Allocation Borrow Scan Iris
open FrameMeta (metaSP)

def endPC (m : Model) := if (m.select .high).isSome then donePC else emptyPC

def endpoint (m : Model) : Option Item → PAddr
  | some _ => Claim.fromUnused
  | none => endPC m

structure Ready (m : Model) (i : Item) (s : State) : Prop extends Constants s.regs where
  inputs : Inputs m s.mem
  offset : s.regs.get 24 = i.pool.next
  side : s.regs.get 23 = i.side.index
  valid : (m.piece i).nonempty = true
  pending : Pending m i.pool s.mem
  ok : PadIntegral.Read imageBank s.mem (metaSP+224) 1 0

structure Post (m : Model) (i : Item) (s t : State) : Prop extends Progress s t where
  inputs : Inputs m t.mem
  outcome : Outcome m t (m.successor i)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (m : Model) (i : Item) (s : State) : Binary.Contract GF :=
  Segment.contract cpu Scan.returnPC (endpoint m (m.successor i)) sites s (Post m i s)

end M0.Runtime.Metadata.ResumeScan
