import M0.Code.AllocatorImage
import M0.Runtime.Kspace.Record.Code
import M0.Runtime.Atomic

/-! From the page-table log return to the first read of the OSDK
frame allocator's CPU-local cache. Only the SIE-clear branch is taken. -/
namespace M0.Runtime.Kspace.Next
open MachCSL M0.Early M0.Bare

def entry := Record.exitPC
def newTable := KA.newKernelTable
def dispatchPC := newTable + 0x14
def allocator : PAddr := KA.frameAlloc
def csrPC := allocator + 14
def testPC := allocator + 0x1c
def locatePC := allocator + 0x36
def exitPC := allocator + 0x4c

def caller := rv_sites% KA.allocatorSnapshot [entry,entry+8]
def prologue := rv_sites% KA.allocatorSnapshot [newTable,dispatchPC]
def dispatch := rv_sites% KA.allocatorSnapshot [dispatchPC,newTable+40]
def allocate := rv_sites% KA.allocatorSnapshot [allocator,csrPC]
def before := caller ++ prologue ++ dispatch ++ allocate
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(csrPC+4,rv_row% KA.allocatorSnapshot [csrPC+4]),
   (csrPC+6,rv_row% KA.allocatorSnapshot [csrPC+6])]
def test := rv_sites% KA.allocatorSnapshot [testPC,testPC+6]
def locate := rv_sites% KA.allocatorSnapshot [locatePC,exitPC]
def after := test ++ locate
def rows := code before ++ csrRows ++ code after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Next
