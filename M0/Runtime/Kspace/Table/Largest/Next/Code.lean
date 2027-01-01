import M0.Runtime.Kspace.Table.Largest.Code
import M0.Runtime.Kspace.Table.DirectMap.Mapper
import M0.Runtime.Kspace.Table.DirectMap.Loop.Code

/-! Both callers of largest_pages start the same loop. The iterator
output slot, permissions and branch targets depend on the call site. -/
namespace M0.Runtime.Kspace.Table.Largest.Next
open MachCSL M0.Early DirectMap

inductive Site where
  | descriptors
  | kernel

def Site.mapper : Site → Mapper
  | .descriptors => .descriptors
  | .kernel => .kernel

def Site.offset : Site → Nat
  | .descriptors => 8
  | .kernel => 184

def entryAt : Site → PAddr
  | .descriptors => Caller.returnPC
  | .kernel => rv_pc% KA.initKernelTable [406]

def startAt : Site → List M0.Early.Site
  | .descriptors => rv_sites% snapshot [entryAt .descriptors,Mapper.advancePC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [entryAt .kernel,Mapper.advancePC .kernel]

def exitPC := KA.cursorMap
def rowsAt (site : Site) := code (startAt site) ++ Mapper.requestRows site.mapper

def entry := entryAt .descriptors
def donePC := Loop.finishedPCAt .descriptors
def start := startAt .descriptors
def rows := code start ++ Mapper.requestRows .descriptors

theorem sizeAt (site : Site) :
    (rowsAt site).length = 40 ∧ ((rowsAt site).map Prod.fst).Nodup := by
  cases site <;> decide +kernel

theorem size : rows.length = 40 ∧ (rows.map Prod.fst).Nodup :=
  sizeAt .descriptors

end M0.Runtime.Kspace.Table.Largest.Next
