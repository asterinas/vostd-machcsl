import M0.Code.MonitorImage
import M0.Runtime.Late.Rcu.Claim.Result

/-! The monitor constructor chooses between an inline mask and a grow call.
The stack address, prior memory and full unsigned CPU count are parameters. -/
namespace M0.Runtime.Late.Rcu.Monitor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

def statusPC := Claim.exitPC
def branchPC := rv_pc% KA.rcuSlow [16]
def outputPC := rv_pc% KA.rcuSlow [35]
def callPC := rv_pc% KA.rcuSlow [36]
def resumePC := rv_pc% KA.rcuSlow [38]

def status := rv_row% KA.monitorSnapshot [statusPC]
def branch := rv_row% KA.monitorSnapshot [branchPC]
def output := rv_row% KA.monitorSnapshot [outputPC]
def call : Call.Pair :=
  ⟨rv_row% KA.monitorSnapshot [callPC],
   rv_row% KA.monitorSnapshot [rv_pc% KA.rcuSlow [37]]⟩

def callRows := [(statusPC,status),(branchPC,branch),(outputPC,output)] ++ Call.rows call callPC

def entryPC := rv_pc% KA.monitorNew [0]
def saveRaPC := rv_pc% KA.monitorNew [1]
def saveS0PC := rv_pc% KA.monitorNew [2]
def saveS1PC := rv_pc% KA.monitorNew [3]
def moveBufPC := rv_pc% KA.monitorNew [4]
def hiPC := rv_pc% KA.monitorNew [5]
def readCountPC := rv_pc% KA.monitorNew [6]
def roundUpPC := rv_pc% KA.monitorNew [7]
def boundPC := rv_pc% KA.monitorNew [8]
def shiftPC := rv_pc% KA.monitorNew [9]
def zeroFirstPC := rv_pc% KA.monitorNew [10]
def zeroLastPC := rv_pc% KA.monitorNew [11]
def choosePC := rv_pc% KA.monitorNew [12]
def vecPC := rv_pc% KA.monitorNew [13]
def capacityPC := rv_pc% KA.monitorNew [14]
def growCallPC := rv_pc% KA.monitorNew [15]
def growJumpPC := rv_pc% KA.monitorNew [16]
def afterGrowPC := rv_pc% KA.monitorNew [17]
def inlineStartPC := rv_pc% KA.monitorNew [19]

def entry := rv_row% KA.monitorSnapshot [entryPC]
def saveRa := rv_row% KA.monitorSnapshot [saveRaPC]
def saveS0 := rv_row% KA.monitorSnapshot [saveS0PC]
def saveS1 := rv_row% KA.monitorSnapshot [saveS1PC]
def moveBuf := rv_row% KA.monitorSnapshot [moveBufPC]
def hi := rv_row% KA.monitorSnapshot [hiPC]
def readCount := rv_row% KA.monitorSnapshot [readCountPC]
def roundUp := rv_row% KA.monitorSnapshot [roundUpPC]
def bound := rv_row% KA.monitorSnapshot [boundPC]
def shift := rv_row% KA.monitorSnapshot [shiftPC]
def zeroFirst := rv_row% KA.monitorSnapshot [zeroFirstPC]
def zeroLast := rv_row% KA.monitorSnapshot [zeroLastPC]
def choose := rv_row% KA.monitorSnapshot [choosePC]
def vec := rv_row% KA.monitorSnapshot [vecPC]
def capacity := rv_row% KA.monitorSnapshot [capacityPC]
def grow : Call.Pair :=
  ⟨rv_row% KA.monitorSnapshot [growCallPC],rv_row% KA.monitorSnapshot [growJumpPC]⟩

def frameRows := [(entryPC,entry),(saveRaPC,saveRa),(saveS0PC,saveS0),(saveS1PC,saveS1),(moveBufPC,moveBuf)]
def sizeRows := [(hiPC,hi),(readCountPC,readCount),(roundUpPC,roundUp),(boundPC,bound),(shiftPC,shift)]
def initRows := [(zeroFirstPC,zeroFirst),(zeroLastPC,zeroLast),(choosePC,choose)]
def growRows := [(vecPC,vec),(capacityPC,capacity)] ++ Call.rows grow growCallPC
def commonRows := frameRows ++ (sizeRows ++ initRows)

def count (n : BitVec 32) := n.setWidth 64
def words (n : BitVec 32) := (count n + 63) >>> (6 : Nat)
def chosenPC (n : BitVec 32) := if n.toNat ≤ 128 then inlineStartPC else vecPC
def base (sp : PAddr) := sp + (-176)
def slot (sp : PAddr) (off : BitVec 12) := base sp + off.signExtend 64

structure Ready (s : State) (sp : PAddr) (n : BitVec 32) : Prop where
  stack : s.regs.get 2 = sp
  slots : ∀ off ∈ [168,160,152,72,96], Writable s.mem (slot sp off)
  countWord : Report.Word s.mem (phys KA.numCpus) 4 n
  disjoint : ∀ off ∈ [168,160,152], apart (phys (slot sp off)) 8 (phys KA.numCpus) 4

def pushed (s : State) (sp : PAddr) := s.set 2 (base sp)
def savedRa (s : State) (sp : PAddr) := stored (pushed s sp) (slot sp 168) 1
def savedS0 (s : State) (sp : PAddr) := stored (savedRa s sp) (slot sp 160) 8
def savedS1 (s : State) (sp : PAddr) := stored (savedS0 s sp) (slot sp 152) 9
def entered (s : State) (sp : PAddr) := (savedS1 s sp).set 8 (s.regs.get 10)
def upper (s : State) := s.set 10 (PcRel.upper hiPC KA.numCpus)
def loaded (s : State) (n : BitVec 32) := (upper s).set 10 (count n)
def rounded (s : State) (n : BitVec 32) := (loaded s n).set 9 (count n + 63)
def compared (s : State) (n : BitVec 32) := (rounded s n).set 11 129
def sized (s : State) (n : BitVec 32) := (compared s n).set 9 (words n)
def first (s : State) (sp : PAddr) := stored s (slot sp 72) 0
def cleared (s : State) (sp : PAddr) := stored (first s sp) (slot sp 96) 0
def result (s : State) (sp : PAddr) (n : BitVec 32) := cleared (sized (entered s sp) n) sp

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (sp : PAddr) (n : BitVec 32) : Binary.Contract GF where
  entry := KA.monitorNew
  exitPC := chosenPC n
  code := commonRows
  pre := s.own cpu
  post := (result s sp n).own cpu

end M0.Runtime.Late.Rcu.Monitor
