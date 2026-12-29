import M0.Runtime.FrameAllocator.Choose.Code

/-! A fresh iteration checks SIE and takes the pool lock. Later
chunks skip the AMO while the lock remains held. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Bare M0.Early

def entry := Choose.exitPC
def csrPC := entry+10
def amoPC := entry+30
def testPC := entry+34
def flagPC := Add.entry+0xe8
def exitPC := flagPC+4

def window : Binary.Snapshot :=
  [⟨entry.toNat,44,0x6622bf05faf50ff6f693454b26af0100000fa0191006b0734689c519890910002573f4d51be346890ff9f513⟩,
   ⟨flagPC.toNat,4,0x00155993⟩]

def check := rv_sites% window [entry,csrPC]
def csrRows : Switch.Code :=
  [(csrPC,rv_row% window [csrPC]),(csrPC+4,rv_row% window [csrPC+4]),
   (csrPC+6,rv_row% window [csrPC+6])]
def amo := rv_row% window [amoPC]
def test := rv_sites% window [testPC,entry+42]
def flag := rv_sites% window [flagPC,exitPC]
def after := test ++ flag
def rows := code check ++ csrRows ++ [(amoPC,amo)] ++ code after

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Lock
