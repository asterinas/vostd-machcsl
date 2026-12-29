import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Current.Code
import M0.Runtime.FrameAllocator.Feed.Code

/-! The first part of OSDK's add_free_memory calls the CPU-ID helper.
On the boot CPU it adds the byte count to the counter linked into
the initial CPU-local template. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL M0.Bare M0.Early

def entry := Feed.exitPC
def copyPC := rv_next% entry [14]
def csrPC := rv_next% entry [15]
def movePC := rv_next% entry [17]
def callPC := rv_next% entry [21]
def resumePC := rv_next% entry [23]
def primaryPC := rv_next% entry [173]
def amoPC := rv_next% primaryPC [3]
def exitPC := rv_next% amoPC [1]

def push := rv_sites% KA.allocatorSnapshot [entry,copyPC]
def copy := rv_sites% KA.allocatorSnapshot [copyPC,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(rv_next% csrPC [1],rv_row% KA.allocatorSnapshot [rv_next% csrPC [1]])]
def move := rv_sites% KA.allocatorSnapshot [movePC,rv_next% movePC [2]]
def call := rv_sites% KA.allocatorSnapshot [callPC,resumePC]
def route := rv_sites% KA.allocatorSnapshot [resumePC,rv_next% resumePC [2]]
def primary := rv_sites% KA.allocatorSnapshot [primaryPC,amoPC]
def amoRow := rv_row% KA.allocatorSnapshot [amoPC]
def before := code (push ++ copy) ++ csrRows ++ code (move ++ call)
def after := code (route ++ primary) ++ [(amoPC,amoRow)]
def rows := before ++ Current.rows ++ after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Add
