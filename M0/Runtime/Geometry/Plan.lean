import M0.Runtime.Geometry.Bounds
import M0.Runtime.Allocation.Plan

namespace M0.Runtime.Input
open MachCSL LeanRV64D

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem plan {allowHigh : Bool} (h : Geometry.Suitable i.config allowHigh) :
    Allocation.Plan i.config allowHigh := by
  cases allowHigh
  · exact Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid)
  exact Allocation.fromInputSpill i (i.validLayout h) h.capacity.1 h.capacity.2.1

end M0.Runtime.Input
