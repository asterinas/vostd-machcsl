import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.Kspace.Record.Code
import M0.Runtime.Atomic

/-! From the page-table log return to the first read of the OSDK
frame allocator's CPU-local cache. Only the SIE-clear branch is taken. -/
namespace M0.Runtime.Kspace.Next
open MachCSL M0.Early M0.Bare

def entry := Record.exitPC
def newTable := KA.newKernelTable
def dispatchPC := rv_next% newTable [10]
def allocator : PAddr := KA.frameAlloc
def csrPC := rv_next% allocator [7]
def testPC := rv_next% allocator [12]
def locatePC := rv_next% allocator [21]
def exitPC := rv_next% allocator [28]

def caller := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [2]]
def prologue := rv_sites% KA.allocatorSnapshot [newTable,dispatchPC]
def dispatch := rv_sites% KA.allocatorSnapshot [dispatchPC,rv_next% newTable [18]]
def allocate := rv_sites% KA.allocatorSnapshot [allocator,csrPC]
def before := caller ++ prologue ++ dispatch ++ allocate
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(rv_next% csrPC [1],rv_row% KA.allocatorSnapshot [rv_next% csrPC [1]]),
   ((rv_next% csrPC [2]),rv_row% KA.allocatorSnapshot [rv_next% csrPC [2]])]
def test := rv_sites% KA.allocatorSnapshot [testPC,rv_next% testPC [2]]
def locate := rv_sites% KA.allocatorSnapshot [locatePC,exitPC]
def after := test ++ locate
def rows := code before ++ csrRows ++ code after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Next
