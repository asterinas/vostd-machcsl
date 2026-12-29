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

def window : Binary.Snapshot :=
  [⟨entry.toNat,66,0x1c0581630005059b4d4080e7000120971005307345090009056384ae00257913100025738432ec6ef06af466f862fc5ee0dae4d6e8d2eccef0caf4a6f8a2fc867119⟩,
   ⟨primaryPC.toNat,14,0x0085302f85a66ac5051300037517⟩]

def push := rv_sites% window [entry,copyPC]
def copy := rv_sites% window [copyPC,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% window [csrPC]),(csrPC+4,rv_row% window [csrPC+4])]
def move := rv_sites% window [movePC,movePC+6]
def call := rv_sites% window [callPC,resumePC]
def route := rv_sites% window [resumePC,resumePC+8]
def primary := rv_sites% window [primaryPC,amoPC]
def amoRow := rv_row% window [amoPC]
def before := code (push ++ copy) ++ csrRows ++ code (move ++ call)
def after := code (route ++ primary) ++ [(amoPC,amoRow)]
def rows := before ++ Current.rows ++ after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Add
