import M0.Runtime.Metadata.Mark.Start.Code
import M0.Runtime.Metadata.Mark.Table
import M0.Runtime.Metadata.Mark.Jump
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Enter the reverse traversal of the published memory regions. The
common entry checks the length before forming the one-past-end pointer. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early M0.Regions.Normalize Borrow

def cursor (j : Nat) : PAddr := KA.earlyInfo + 0x38 + BitVec.ofNat 64 (24*j)

structure Registers (r : RegMap) (j : Nat) : Prop where
  base : r.get 8 = KA.earlyInfo + 0x38
  jumps : r.get 18 = jumpBase
  limit : r.get 19 = 6
  mask : r.get 20 = 0x4b
  endp : r.get 21 = cursor j

namespace Start

structure Ready (rs : List Region) (s : State) : Prop where
  base : s.regs.get 8 = KA.earlyInfo
  nonempty : rs ≠ []
  table : Table rs s.mem

structure Post (s t : State) (n : Nat) : Prop extends Registers t.regs n where
  first : t.regs.get 10 = 0
  sp : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3
  info : t.regs.get 9 = s.regs.get 9
  mem : t.mem = s.mem

open Iris
def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (high : Bool) (s : State) (rs : List Region) : Binary.Contract GF :=
  Segment.contract cpu (entry high) loopPC allSites s (fun t => Post s t rs.length)

end Start
end M0.Runtime.Metadata.Mark
