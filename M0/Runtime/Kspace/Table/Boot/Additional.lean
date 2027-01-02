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

def descriptorRows := Cursor.Child.extra ++ Cursor.Child.Advance.extra ++
  Cursor.Copy.Call.descriptors.rows ++ Largest.Caller.rows ++ Largest.rows ++ Largest.Next.rows ++
  DirectMap.Forward.Boundary.extra ++ descriptorTest ++ DescriptorMap.Drop.extra ++
  KernelResume.Activate.reserve ++ KernelStart.extra ++ KernelOnce.rows ++ KernelResume.rows
def boundaryRows := directBoundary ++ descriptorRows

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem boundarySize : boundaryRows.length = 668 ∧ (boundaryRows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Kspace.Table.Boot
