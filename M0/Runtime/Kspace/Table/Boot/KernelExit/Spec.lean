import M0.Runtime.Kspace.Table.Boot.KernelStart.Code
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Callee.Epilogue
import M0.Runtime.Metadata.Callee.Frame

/-! Release the preemption guard and pop the kernel table builder's
frame. The saved register values, including the return address, come
from the actual caller stack. A separate link is needed for a fixed
return target. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelExit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

def slots := (Callee.Frame.slots 416).take 11
def returnPC := rv_pc% KA.initKernelTable [543]
def pop := KernelStart.restore.take 12
def rows := Guard.releaseRows ++ code pop

def Saved (m : Memory) (sp : PAddr) (r : RegMap) : Prop :=
  r.get 2 = sp + 416 ∧ ∀ c ∈ slots, Read imageBank m (sp + c.2.signExtend 64) 8 (r.get c.1)

def Fits (sp : PAddr) : Prop :=
  ∀ c ∈ slots, legal (sp + c.2.signExtend 64) 8 imageBank = true ∧
    (physical (sp + c.2.signExtend 64)).toNat + 8 ≤ initRoPA.toNat

instance (sp : PAddr) : Decidable (Fits sp) := by unfold Fits; infer_instance

structure Ready (s : State) (sp gp : PAddr) (x : BitVec 32) (r : RegMap) : Prop where
  ra : s.regs.get 1 = KernelStart.restorePC
  stack : s.regs.get 2 = sp
  base : s.regs.get 3 = gp
  counter : Guard.Ready x s
  high : initRoPA.toNat ≤ (physical (Guard.counter s.regs)).toNat
  fits : Fits sp
  saved : Saved s.mem sp r

structure Post (s t : State) (sp gp : PAddr) (x : BitVec 32) (r : RegMap) : Prop where
  stack : t.regs.get 2 = sp + 416
  base : t.regs.get 3 = gp
  restored : ∀ i ∈ slots.map Prod.fst, t.regs.get i = r.get i
  count : Word t.mem (physical (Guard.counter s.regs)) 4 (x-1)
  writes : Writes s.mem t.mem (physical (Guard.counter s.regs)) 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (sp gp : PAddr) (x : BitVec 32) (r : RegMap) : Binary.Contract GF where
  entry := KA.decGuard
  exitPC := returnPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t sp gp x r⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Boot.KernelExit
