import M0.Runtime.Late.Rcu.Spec

/-! The first half of the byte compare-exchange works on the whole
containing word. A nonzero low byte branches around the SC. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

def extractPC := rv_pc% KA.rcuSlow [8]
def testPC := rv_pc% KA.rcuSlow [9]
def deltaPC := rv_pc% KA.rcuSlow [10]
def selectPC := rv_pc% KA.rcuSlow [11]
def mergePC := rv_pc% KA.rcuSlow [12]
def scPC := rv_pc% KA.rcuSlow [13]
def retryPC := rv_pc% KA.rcuSlow [14]
def exitPC := rv_pc% KA.rcuSlow [15]

def lr := rv_row% KA.rcuSnapshot [lrPC]
def extract := rv_row% KA.rcuSnapshot [extractPC]
def test := rv_row% KA.rcuSnapshot [testPC]
def delta := rv_row% KA.rcuSnapshot [deltaPC]
def selectBits := rv_row% KA.rcuSnapshot [selectPC]
def merge := rv_row% KA.rcuSnapshot [mergePC]

def probe := [(lrPC,lr),(extractPC,extract),(testPC,test)]
def prepare := [(deltaPC,delta),(selectPC,selectBits),(mergePC,merge)]
def rows := probe ++ prepare

structure Ready (s : State) (va : PAddr) (v : BitVec 32) : Prop where
  addr : s.regs.get 11 = va
  mask : s.regs.get 10 = 255
  one : s.regs.get 12 = 1
  data : KernelFields.containsVA va
  aligned : va.toNat % 4 = 0
  offset : (phys va).toNat % 4 = 0
  ram : kernelWindow.contains (phys va) 4
  word : Report.Word s.mem (phys va) 4 v

def low (v : BitVec 32) : PAddr := v.signExtend 64 &&& 255
def candidate (v : BitVec 32) : PAddr :=
  ((v.signExtend 64 ^^^ 1) &&& 255) ^^^ v.signExtend 64

def loaded (s : State) (v : BitVec 32) := s.set 13 (v.signExtend 64)
def checked (s : State) (v : BitVec 32) := (loaded s v).set 14 (low v)
def changed (s : State) (v : BitVec 32) := (checked s v).set 14 (v.signExtend 64 ^^^ 1)
def selected (s : State) (v : BitVec 32) := (changed s v).set 14 ((v.signExtend 64 ^^^ 1) &&& 255)
def preparedWord (s : State) (v : BitVec 32) := (selected s v).set 14 (candidate v)
def destination (v : BitVec 32) := if low v = 0 then deltaPC else exitPC

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (v : BitVec 32) : Binary.Contract GF where
  entry := lrPC
  exitPC := destination v
  code := probe
  pre := s.own cpu
  post := (checked s v).own cpu

end M0.Runtime.Late.Rcu.Claim
