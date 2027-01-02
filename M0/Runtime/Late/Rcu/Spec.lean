import M0.Runtime.Late.Probe.Rcu
import M0.Code.RcuImage

/-! Entry of the RCU monitor's Once slow path. The frame pointer and
object address are caller parameters. Only the two saved words require
write permission. Execution stops immediately before the LR.W.AQ. -/
namespace M0.Runtime.Late.Rcu
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

def savePC := rv_pc% KA.rcuSlow [1]
def secondPC := rv_pc% KA.rcuSlow [2]
def movePC := rv_pc% KA.rcuSlow [3]
def maskPC := rv_pc% KA.rcuSlow [4]
def fieldPC := rv_pc% KA.rcuSlow [5]
def onePC := rv_pc% KA.rcuSlow [6]
def lrPC := rv_pc% KA.rcuSlow [7]

def push := rv_row% KA.rcuSnapshot [KA.rcuSlow]
def link := rv_row% KA.rcuSnapshot [savePC]
def spill := rv_row% KA.rcuSnapshot [secondPC]
def copy := rv_row% KA.rcuSnapshot [movePC]
def mask := rv_row% KA.rcuSnapshot [maskPC]
def field := rv_row% KA.rcuSnapshot [fieldPC]
def one := rv_row% KA.rcuSnapshot [onePC]

def rows := [(KA.rcuSlow,push),(savePC,link),(secondPC,spill),(movePC,copy),
  (maskPC,mask),(fieldPC,field),(onePC,one)]

def frame (sp : PAddr) := sp + (-144)
def raSlot (sp : PAddr) := frame sp + 136
def s0Slot (sp : PAddr) := frame sp + 128

structure Writable (m : Memory) (va : PAddr) : Prop where
  inImage : KernelFields.containsVA va
  aligned : va.toNat % 8 = 0
  offset : (phys va).toNat % 8 = 0
  ram : kernelWindow.contains (phys va) 8
  word : Has m (phys va) 8

structure Ready (s : State) (sp : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  first : Writable s.mem (raSlot sp)
  second : Writable s.mem (s0Slot sp)
  separate : apart (phys (s0Slot sp)) 8 (phys (raSlot sp)) 8

def pushed (s : State) (sp : PAddr) := s.set 2 (frame sp)
def stored (s : State) (va : PAddr) (rt : Binary.Reg) : State :=
  ⟨s.regs,put (phys va) 8 (s.regs.get rt) s.mem⟩
def saved (s : State) (sp : PAddr) := stored (pushed s sp) (raSlot sp) 1
def spilled (s : State) (sp : PAddr) := stored (saved s sp) (s0Slot sp) 8
def moved (s : State) (sp : PAddr) := (spilled s sp).set 8 (s.regs.get 10)
def masked (s : State) (sp : PAddr) := (moved s sp).set 10 255
def addressed (s : State) (sp : PAddr) := (masked s sp).set 11 (s.regs.get 10 + 120)
def result (s : State) (sp : PAddr) := (addressed s sp).set 12 1

structure Post (s t : State) (sp : PAddr) : Prop where
  stack : t.regs.get 2 = frame sp
  base : t.regs.get 8 = s.regs.get 10
  mask : t.regs.get 10 = 255
  flag : t.regs.get 11 = s.regs.get 10 + 120
  one : t.regs.get 12 = 1
  ra : Report.Word t.mem (phys (raSlot sp)) 8 (s.regs.get 1)
  saved : Report.Word t.mem (phys (s0Slot sp)) 8 (s.regs.get 8)
  writes : ∃ m, Writes s.mem m (phys (raSlot sp)) 8 ∧ Writes m t.mem (phys (s0Slot sp)) 8

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

structure Access (cpu : CPU) (c : MConf) (K : IProp GF) : Prop extends Probe.Access cpu c K where
  write : ∀ va, KernelFields.containsVA va → transSpecA cpu c K va (.Store .Data) (phys va)

def contract (cpu : CPU) (s : State) (sp : PAddr) : Binary.Contract GF where
  entry := KA.rcuSlow
  exitPC := lrPC
  code := rows
  pre := s.own cpu
  post := (result s sp).own cpu

end M0.Runtime.Late.Rcu
