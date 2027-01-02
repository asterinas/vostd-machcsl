import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Link

/-! Restore the caller after switching page tables. The same contract
works for any saved link and any translation resource that supports
the three fetches and one stack load. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Return
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def adjustPC := rv_pc% KA.activateKernelTable [29]
def retPC := rv_pc% KA.activateKernelTable [30]
def readRow := rv_row% KA.tableActivateSnapshot [finishPC]
def adjustRow := rv_row% KA.tableActivateSnapshot [adjustPC]
def retRow := rv_row% KA.tableActivateSnapshot [retPC]
def rows := [(finishPC,readRow),(adjustPC,adjustRow),(retPC,retRow)]

structure Ready (s : State) (sp link : PAddr) : Prop where
  stack : s.regs.get 2 = frame sp
  saved : PadIntegral.Read imageBank s.mem (slot sp) 8 link

def restored (s : State) (sp link : PAddr) := (s.set 1 link).set 2 sp

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

structure Access (cpu : CPU) (cfg : MConf) (K : IProp GF) (sp : PAddr) : Prop where
  token : K ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ K)
  fetch : ∀ va : PAddr, finishPC.toNat ≤ va.toNat → va.toNat < finishPC.toNat + 8 →
    transSpecX cpu cfg K va (phys va)
  read : transSpecA cpu cfg K (slot sp) (.Load .Data) (physical (slot sp))

def contract (cpu : CPU) (s : State) (sp link : PAddr) : Binary.Contract GF where
  entry := finishPC
  exitPC := jumpPc link
  code := rows
  pre := s.own cpu
  post := (restored s sp link).own cpu

end M0.Runtime.Kspace.Table.Boot.KernelResume.Return
