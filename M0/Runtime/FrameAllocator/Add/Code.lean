import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Current.Code
import M0.Runtime.FrameAllocator.Feed.Code

/-! The first part of OSDK's add_free_memory calls the CPU-ID helper.
On the boot CPU it adds the byte count to the counter linked into
the initial CPU-local template. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL M0.Bare M0.Early

def entry := Feed.exitPC
def copyPC := entry + 28
def csrPC := entry + 30
def movePC := entry + 38
def callPC := entry + 50
def resumePC := entry + 58
def primaryPC := entry + 0x200
def amoPC := primaryPC + 10
def exitPC := amoPC + 4

def push := rv_sites% KA.allocatorSnapshot [entry,copyPC]
def copy := rv_sites% KA.allocatorSnapshot [copyPC,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% KA.allocatorSnapshot [csrPC]),(csrPC+4,rv_row% KA.allocatorSnapshot [csrPC+4])]
def move := rv_sites% KA.allocatorSnapshot [movePC,movePC+6]
def call := rv_sites% KA.allocatorSnapshot [callPC,resumePC]
def route := rv_sites% KA.allocatorSnapshot [resumePC,resumePC+8]
def primary := rv_sites% KA.allocatorSnapshot [primaryPC,amoPC]
def amoRow := rv_row% KA.allocatorSnapshot [amoPC]
def before := code (push ++ copy) ++ csrRows ++ code (move ++ call)
def after := code (route ++ primary) ++ [(amoPC,amoRow)]
def rows := before ++ Current.rows ++ after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Add
