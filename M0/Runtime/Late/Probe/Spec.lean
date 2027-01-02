import M0.Runtime.Format.KernelFields.Image
import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Spec

/-! The short Once fast path after activation. A probe loads a single
signed byte, orders the read, and tests for the ready value. A preceding
probe may already have materialized 2 in s0. Both outcomes are explicit. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

structure Site where
  pc : PAddr
  flag : PAddr
  slow : PAddr
  high : Binary.Row
  load : Binary.Row
  literal : Option Binary.Row
  fence : Binary.Row
  test : Binary.Row

namespace Site

def loPC (p : Site) := p.high.npc p.pc
def afterLoad (p : Site) := p.load.npc p.loPC
def fencePC (p : Site) :=
  match p.literal with
  | none => p.afterLoad
  | some i => i.npc p.afterLoad
def testPC (p : Site) := p.fence.npc p.fencePC
def fallthrough (p : Site) := p.test.npc p.testPC
def displacement (p : Site) := (p.slow - p.testPC).extractLsb' 0 13

def suffix (p : Site) := [(p.fencePC,p.fence),(p.testPC,p.test)]
def rows (p : Site) : Binary.Code :=
  (p.pc,p.high) :: (p.loPC,p.load) ::
    (match p.literal with
    | none => p.suffix
    | some i => (p.afterLoad,i) :: p.suffix)

def upper (p : Site) (s : State) := s.set 10 (PcRel.upper p.pc p.flag)
def loaded (p : Site) (s : State) (v : BitVec 8) := (p.upper s).set 10 (v.signExtend 64)
def result (p : Site) (s : State) (v : BitVec 8) :=
  if p.literal.isSome then (p.loaded s v).set 8 2 else p.loaded s v

def exitPC (p : Site) (v : BitVec 8) := if v = 2 then p.fallthrough else p.slow

end Site

structure Fetch (pc : PAddr) : Prop where
  ram : kernelWindow.contains (phys pc) 4
  aligned : pc.toNat % 2 = 0
  offset : (phys pc).toNat % 4 = pc.toNat % 4
  lo : KernelFields.containsVA pc
  hi : KernelFields.containsVA (pc+2)
  linear : phys (pc+2) = phys pc + 2

structure Linked (p : Site) : Prop where
  high : p.high.op.ast = .UTYPE (PcRel.hi20 p.pc p.flag,.Regidx 10,.AUIPC)
  load : p.load.op.ast = .LOAD (PcRel.lo12 p.pc p.flag,.Regidx 10,.Regidx 10,false,1)
  addr : PcRel.upper p.pc p.flag + (PcRel.lo12 p.pc p.flag).signExtend 64 = p.flag
  literal : ∀ i, p.literal = some i → i.op.ast = .ITYPE (2,.Regidx 0,.Regidx 8,.ADDI)
  fence : p.fence.op.ast = .FENCE (0,2,3,.Regidx 0,.Regidx 0)
  test : p.test.op.ast = .BTYPE (p.displacement,.Regidx 8,.Regidx 10,.BNE)
  target : p.testPC + p.displacement.signExtend 64 = p.slow
  even : p.slow.toNat % 2 = 0
  data : KernelFields.containsVA p.flag
  ram : kernelWindow.contains (phys p.flag) 1
  first : Fetch p.pc
  second : Fetch p.loPC
  third : p.literal.isSome = true → Fetch p.afterLoad
  barrier : Fetch p.fencePC
  branch : Fetch p.testPC

structure Ready (p : Site) (s : State) (v : BitVec 8) : Prop where
  flag : Report.Word s.mem (phys p.flag) 1 v
  reuse : p.literal = none → s.regs.get 8 = 2

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

structure Access (cpu : CPU) (c : MConf) (K : IProp GF) : Prop where
  token : K ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ K)
  fetch : ∀ va, KernelFields.containsVA va → transSpecX cpu c K va (phys va)
  read : ∀ va, KernelFields.containsVA va → transSpecA cpu c K va (.Load .Data) (phys va)

def contract (p : Site) (cpu : CPU) (s : State) (v : BitVec 8) : Binary.Contract GF where
  entry := p.pc
  exitPC := p.exitPC v
  code := p.rows
  pre := s.own cpu
  post := (p.result s v).own cpu

end M0.Runtime.Late.Probe
