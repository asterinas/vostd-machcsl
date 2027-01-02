import M0.Code.ResizeImage
import M0.Runtime.Late.Rcu.Monitor.Call

/-! Inline SmallVec setup. The two uninitialized payload words are
arbitrary machine values. Both are moved before calling resize. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

def lenPC := rv_pc% KA.monitorNew [19]
def lowPC := rv_pc% KA.monitorNew [20]
def highPC := rv_pc% KA.monitorNew [21]
def capPC := rv_pc% KA.monitorNew [22]
def saveLenPC := rv_pc% KA.monitorNew [23]
def saveLowPC := rv_pc% KA.monitorNew [24]
def saveHighPC := rv_pc% KA.monitorNew [25]
def saveCapPC := rv_pc% KA.monitorNew [26]
def addressPC := rv_pc% KA.monitorNew [27]
def argPC := rv_pc% KA.monitorNew [28]
def zeroPC := rv_pc% KA.monitorNew [29]
def callPC := rv_pc% KA.monitorNew [30]
def jumpPC := rv_pc% KA.monitorNew [31]
def returnPC := rv_pc% KA.monitorNew [32]

def lenOp := rv_row% KA.resizeSnapshot [lenPC]
def lowOp := rv_row% KA.resizeSnapshot [lowPC]
def highOp := rv_row% KA.resizeSnapshot [highPC]
def capOp := rv_row% KA.resizeSnapshot [capPC]
def saveLenOp := rv_row% KA.resizeSnapshot [saveLenPC]
def saveLowOp := rv_row% KA.resizeSnapshot [saveLowPC]
def saveHighOp := rv_row% KA.resizeSnapshot [saveHighPC]
def saveCapOp := rv_row% KA.resizeSnapshot [saveCapPC]
def addressOp := rv_row% KA.resizeSnapshot [addressPC]
def argOp := rv_row% KA.resizeSnapshot [argPC]
def zeroOp := rv_row% KA.resizeSnapshot [zeroPC]
def invokePair : Call.Pair := ⟨rv_row% KA.resizeSnapshot [callPC],rv_row% KA.resizeSnapshot [jumpPC]⟩

def rows := [(lenPC,lenOp),(lowPC,lowOp),(highPC,highOp),(capPC,capOp),
  (saveLenPC,saveLenOp),(saveLowPC,saveLowOp),(saveHighPC,saveHighOp),(saveCapPC,saveCapOp),
  (addressPC,addressOp),(argPC,argOp),(zeroPC,zeroOp)] ++ Call.rows invokePair callPC

def cell (sp : PAddr) (off : BitVec 12) := sp + off.signExtend 64

structure Ready (s : State) (sp x y : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  slots : ∀ off ∈ [72,80,88,96,120,128,136,144], Writable s.mem (cell sp off)
  len : Report.Word s.mem (phys (cell sp 72)) 8 0
  low : Report.Word s.mem (phys (cell sp 80)) 8 x
  high : Report.Word s.mem (phys (cell sp 88)) 8 y
  cap : Report.Word s.mem (phys (cell sp 96)) 8 0

def r0 (s : State) := s.set 10 0
def r1 (s : State) (x : PAddr) := (r0 s).set 11 x
def r2 (s : State) (x y : PAddr) := (r1 s x).set 12 y
def r3 (s : State) (x y : PAddr) := (r2 s x y).set 13 0
def w0 (s : State) (sp x y : PAddr) := stored (r3 s x y) (cell sp 120) 10
def w1 (s : State) (sp x y : PAddr) := stored (w0 s sp x y) (cell sp 128) 11
def w2 (s : State) (sp x y : PAddr) := stored (w1 s sp x y) (cell sp 136) 12
def w3 (s : State) (sp x y : PAddr) := stored (w2 s sp x y) (cell sp 144) 13
def addr (s : State) (sp x y : PAddr) := (w3 s sp x y).set 10 (cell sp 120)
def sizeArg (s : State) (sp x y : PAddr) := (addr s sp x y).set 11 (s.regs.get 9)
def fillArg (s : State) (sp x y : PAddr) := (sizeArg s sp x y).set 12 0
def result (s : State) (sp x y : PAddr) := (fillArg s sp x y).set 1 returnPC

structure Post (s t : State) (sp x y : PAddr) : Prop where
  stack : t.regs.get 2 = sp
  receiver : t.regs.get 10 = cell sp 120
  size : t.regs.get 11 = s.regs.get 9
  fill : t.regs.get 12 = 0
  link : t.regs.get 1 = returnPC
  len : Report.Word t.mem (phys (cell sp 120)) 8 0
  low : Report.Word t.mem (phys (cell sp 128)) 8 x
  high : Report.Word t.mem (phys (cell sp 136)) 8 y
  cap : Report.Word t.mem (phys (cell sp 144)) 8 0
  layout : Shape s.mem t.mem

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (sp x y : PAddr) : Binary.Contract GF where
  entry := inlineStartPC
  exitPC := KA.monitorResize
  code := rows
  pre := s.own cpu
  post := (result s sp x y).own cpu

end M0.Runtime.Late.Rcu.Monitor.Resize
