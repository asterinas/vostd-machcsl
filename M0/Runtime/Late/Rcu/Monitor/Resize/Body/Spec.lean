import M0.Runtime.Late.Rcu.Spill
import M0.Code.ResizeBodyImage
import M0.Code.ResizeImage

/-! Entry of SmallVec::resize for a fresh inline vector and any positive
requested length. The vector contents and fill value are unconstrained. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize.Body
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

def pushPC := rv_pc% KA.monitorResize [0]
def raPC := rv_pc% KA.monitorResize [1]
def s0PC := rv_pc% KA.monitorResize [2]
def s1PC := rv_pc% KA.monitorResize [3]
def s2PC := rv_pc% KA.monitorResize [4]
def s3PC := rv_pc% KA.monitorResize [5]
def s4PC := rv_pc% KA.monitorResize [6]
def s5PC := rv_pc% KA.monitorResize [7]
def s6PC := rv_pc% KA.monitorResize [8]
def readPC := rv_pc% KA.monitorResize [9]
def twoPC := rv_pc% KA.monitorResize [10]
def testPC := rv_pc% KA.monitorResize [11]
def movePC := rv_pc% KA.monitorResize [12]
def addressPC := rv_pc% KA.monitorResize [13]
def comparePC := rv_pc% KA.monitorResize [14]
def nextPC := rv_pc% KA.monitorResize [15]
def extendPC := rv_pc% KA.monitorResize [25]

def pushOp := rv_row% KA.resizeBodySnapshot [pushPC]
def raOp := rv_row% KA.resizeBodySnapshot [raPC]
def s0Op := rv_row% KA.resizeBodySnapshot [s0PC]
def s1Op := rv_row% KA.resizeBodySnapshot [s1PC]
def s2Op := rv_row% KA.resizeBodySnapshot [s2PC]
def s3Op := rv_row% KA.resizeBodySnapshot [s3PC]
def s4Op := rv_row% KA.resizeBodySnapshot [s4PC]
def s5Op := rv_row% KA.resizeBodySnapshot [s5PC]
def s6Op := rv_row% KA.resizeBodySnapshot [s6PC]
def readOp := rv_row% KA.resizeBodySnapshot [readPC]
def twoOp := rv_row% KA.resizeBodySnapshot [twoPC]
def testOp := rv_row% KA.resizeBodySnapshot [testPC]
def moveOp := rv_row% KA.resizeBodySnapshot [movePC]
def addressOp := rv_row% KA.resizeBodySnapshot [addressPC]
def compareOp := rv_row% KA.resizeBodySnapshot [comparePC]

def saves : List Spill.Slot :=
  [⟨raPC,raOp,1,56⟩,
   ⟨s0PC,s0Op,8,48⟩,
   ⟨s1PC,s1Op,9,40⟩,
   ⟨s2PC,s2Op,18,32⟩,
   ⟨s3PC,s3Op,19,24⟩,
   ⟨s4PC,s4Op,20,16⟩,
   ⟨s5PC,s5Op,21,8⟩,
   ⟨s6PC,s6Op,22,0⟩]

def tailRows : Binary.Code := [(readPC,readOp),(twoPC,twoOp),(testPC,testOp),
  (movePC,moveOp),(addressPC,addressOp),(comparePC,compareOp)]
def rows := (pushPC,pushOp) :: (Spill.code saves ++ tailRows)

def frame (sp : PAddr) := sp + (-64)
def capacityAt (ptr : PAddr) := ptr + 24

structure Ready (s : State) (sp ptr : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  receiver : s.regs.get 10 = ptr
  positive : 0 < (s.regs.get 11).toNat
  slots : Spill.Space saves (frame sp) s.mem
  cap : Writable s.mem (capacityAt ptr)
  empty : Report.Word s.mem (phys (capacityAt ptr)) 8 0
  separate : ∀ x ∈ saves, apart (phys (x.addr (frame sp))) 8 (phys (capacityAt ptr)) 8

def pushed (s : State) (sp : PAddr) := s.set 2 (frame sp)
def saved (s : State) (sp : PAddr) := Spill.run (frame sp) (pushed s sp) saves
def loaded (s : State) (sp : PAddr) := (saved s sp).set 13 0
def bound (s : State) (sp : PAddr) := (loaded s sp).set 14 2
def moved (s : State) (sp : PAddr) := (bound s sp).set 14 0
def result (s : State) (sp ptr : PAddr) := (moved s sp).set 9 (capacityAt ptr)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (sp ptr : PAddr) : Binary.Contract GF where
  entry := KA.monitorResize
  exitPC := extendPC
  code := rows
  pre := s.own cpu
  post := (result s sp ptr).own cpu

end M0.Runtime.Late.Rcu.Monitor.Resize.Body
