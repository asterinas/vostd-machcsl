import M0.Runtime.Kspace.Pool.LocalInsert.Claim
import M0.Runtime.Kspace.Pool.LocalInsert.Rear
import M0.Runtime.Kspace.Pool.Local.Update

/-! Keep both `get_slot` calls on the same code window. The path
can traverse either call without requiring duplicated code ownership. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early FrameAllocator FrameAllocator.Insertion
open FrameAllocator.Lists (Model)

def localRows := code (front.push ++ front.setup) ++ [(entry+32,front.shift)] ++
  code (front.check ++ front.resume) ++ Activate.rows (entry+76) activate ++
  Check.rows ++ Rear.rows

def rows := localRows ++ FrameAllocator.Resolve.rows

def reuse (b : BootConfig) (lo : PAddr) (k : Nat) (l : Model) :=
  Check.issued b lo k (l.tag k) || l.tag k != 0

def route (b : BootConfig) (lo : PAddr) (k : Nat) (l : Model) :=
  Entry.rows entry front ++ Activate.rows (entry+76) activate ++ Check.route b lo k (l.tag k) ++
    Rear.route (reuse b lo k l) (l.heads k)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem size : localRows.length = 132 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.LocalInsert
