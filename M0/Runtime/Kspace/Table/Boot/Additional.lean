import M0.Runtime.Kspace.Table.Boot.KernelOnce.Code
import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Code
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Code
import M0.Runtime.Kspace.Table.DirectMap.Forward.Code
import M0.Runtime.Kspace.Table.DirectMap.Loop.Code
import M0.Runtime.Kspace.Table.DirectMap.Replace.Return.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Code
import M0.Runtime.Kspace.Table.DirectMap.Tail.Code
import M0.Runtime.Kspace.Table.DirectMap.Drop.Code
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Code
import M0.Runtime.Kspace.Table.DirectMap.Resume.Code
import M0.Runtime.Kspace.Table.DirectMap.Next.Code
import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Code
import M0.Runtime.Kspace.Table.Cursor.Copy.Code
import M0.Runtime.Kspace.Table.Largest.Next.Code
import M0.Code.LateImage
import M0.Code.RcuImage
import M0.Code.MonitorImage
import M0.Code.ResizeImage

/-! Reserve only the sites that are new to the startup program.
The descriptor mapper supplies the encoder, and the first direct-map
request already includes the shared selector and argument stores. -/
namespace M0.Runtime.Kspace.Table.Boot
open DirectMap.PTE

def leafRows := DirectMap.Replace.rows ++ (Vacant.rows ++ Item.rows)
def storeRows := Address.rows ++ Write.rows
def extraRows := leafRows ++ storeRows ++ DirectMap.PTE.Return.rows ++
  DirectMap.Replace.Return.rows ++ DirectMap.Tail.rows ++ DirectMap.Forward.rows
def additional := extraRows ++ Early.code DirectMap.Loop.test
def exitRows := DirectMap.Resume.rows ++ (DirectMap.Empty.rows ++ DirectMap.Next.rows) ++
  Early.code DirectMap.Forward.probe
def directBoundary := (DirectMap.Down.rows ++ DirectMap.Vacancy.rows) ++
  (DirectMap.Drop.rows ++ DirectMap.Release.rows ++ DirectMap.Release.Branch.extra) ++ exitRows

def descriptorTest := Early.code (DirectMap.Loop.testAt .descriptors)

/-- Freeze the first status check, its slow edge and the RCU claim
before the allocation loops take ownership of the remaining pool. -/
def rcuReserve :=
  (rv_code% KA.lateSnapshot [rv_pc% KA.ostdInit [79],rv_pc% KA.ostdInit [84]]) ++
  (rv_code% KA.lateSnapshot [rv_pc% KA.ostdInit [135],rv_pc% KA.ostdInit [139]]) ++
  (rv_code% KA.rcuSnapshot [KA.rcuSlow,rv_pc% KA.rcuSlow [15]])

/-- Both successors of the inline capacity test are reserved up front.
The actual path still depends on the live NUM_CPUS load. -/
def monitorReserve :=
  (rv_code% KA.monitorSnapshot [rv_pc% KA.rcuSlow [15],rv_pc% KA.rcuSlow [17]]) ++
  (rv_code% KA.monitorSnapshot [rv_pc% KA.rcuSlow [35],rv_pc% KA.rcuSlow [38]]) ++
  (rv_code% KA.monitorSnapshot [KA.monitorNew,rv_pc% KA.monitorNew [17]])

def resizeReserve := rv_code% KA.resizeSnapshot [rv_pc% KA.monitorNew [19],rv_pc% KA.monitorNew [32]]

def descriptorRows := Cursor.Child.extra ++ Cursor.Child.Advance.extra ++
  Cursor.Copy.Call.descriptors.rows ++ Largest.Caller.rows ++ Largest.rows ++ Largest.Next.rows ++
  DirectMap.Forward.Boundary.extra ++ descriptorTest ++ DescriptorMap.Drop.extra ++
  KernelResume.Activate.reserve ++ KernelStart.extra ++ KernelOnce.rows ++ KernelResume.rows ++
  rcuReserve ++ monitorReserve ++ resizeReserve
def boundaryRows := directBoundary ++ descriptorRows

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem boundarySize : boundaryRows.length = 727 ∧ (boundaryRows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Kspace.Table.Boot
