import M0.Runtime.Kspace.Table.Boot.KernelResume.Code
import M0.Runtime.Kspace.Table.Boot.KernelOnce.Caller

/-! The activation prefix needs just the caller's free spill slot and
the two published fields. It works for any pointer value. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

def frame (sp : PAddr) := sp + (-48)
def slot (sp : PAddr) := frame sp + 40

def Fits (sp : PAddr) : Prop :=
  legal (slot sp) 8 imageBank = true ∧
    (physical (slot sp)).toNat + 8 ≤ initRoPA.toNat

instance (sp : PAddr) : Decidable (Fits sp) := by unfold Fits; infer_instance

structure Fields (m : Memory) (value : PAddr) : Prop where
  data : Word m tablePA 8 value
  flag : Word m (tablePA+8) 1 2

structure Ready (s : State) (sp value : PAddr) : Prop extends Fields s.mem value where
  stack : s.regs.get 2 = sp
  fits : Fits sp
  room : Has s.mem (physical (slot sp)) 8

structure Post (s t : State) (sp value : PAddr) : Prop extends Fields t.mem value where
  stack : t.regs.get 2 = frame sp
  saved : Read imageBank t.mem (slot sp) 8 backPC
  root : t.regs.get 10 = value
  inc : t.regs.get 11 = 1
  ref : t.regs.get 12 = value + 40
  writes : Writes s.mem t.mem (physical (slot sp)) 8
  keeps : ∀ k : BitVec 5, k ∉ [1,2,10,11,12] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (sp value : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := refPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t sp value⌝ ∗ t.own cpu


end M0.Runtime.Kspace.Table.Boot.KernelResume
