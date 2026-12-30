import M0.Runtime.Kspace.Pool.Finish.Spec
import M0.Runtime.Kspace.Pool.Detach.Code

/-! Both monomorphizations share the same drop callback. The immediate
offset of the total in the load and store fixes the table capacity.
The location of the table is a caller argument. -/
namespace M0.Runtime.Kspace.Pool.Finish.At
open MachCSL M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Detach (Target)

namespace Hart

def exactPC := rv_pc% KA.localAllocChunk [126]
def splitPC := rv_pc% KA.localAllocChunk [128]
def debitPC := rv_pc% KA.localAllocChunk [129]
def shiftPC := rv_pc% KA.localAllocChunk [131]
def sumPC := rv_pc% KA.localAllocChunk [132]
def clearPC := rv_pc% KA.localAllocChunk [135]
def callPC := rv_pc% KA.localAllocChunk [136]
def exitPC := rv_pc% KA.localAllocChunk [139]

def exactPath := rv_sites% KA.poolLocalTakeSnapshot [exactPC,splitPC]
def splitPath := rv_sites% KA.poolLocalTakeSnapshot [splitPC,debitPC]
def readTotal := rv_sites% KA.poolLocalTakeSnapshot [debitPC,shiftPC]
def shiftRow := rv_row% KA.poolLocalTakeSnapshot [shiftPC]
def commit := rv_sites% KA.poolLocalTakeSnapshot [sumPC,clearPC]
def clearRow := rv_row% KA.poolLocalTakeSnapshot [clearPC]
def call := rv_sites% KA.poolLocalTakeSnapshot [callPC,exitPC]

end Hart

variable (src : Target)

def cap := src.pick 32 18
def exactPC := src.pick Finish.exactPC Hart.exactPC
def splitPC := src.pick Finish.splitPC Hart.splitPC
def debitPC := src.pick Finish.debitPC Hart.debitPC
def shiftPC := src.pick Finish.shiftPC Hart.shiftPC
def sumPC := src.pick Finish.sumPC Hart.sumPC
def clearPC := src.pick Finish.clearPC Hart.clearPC
def callPC := src.pick Finish.callPC Hart.callPC
def exitPC := src.pick Finish.exitPC Hart.exitPC
def exactPath := src.pick Finish.exactPath Hart.exactPath
def splitPath := src.pick Finish.splitPath Hart.splitPath
def readTotal := src.pick Finish.readTotal Hart.readTotal
def shiftRow := src.pick Finish.shiftRow Hart.shiftRow
def commit := src.pick Finish.commit Hart.commit
def clearRow := src.pick Finish.clearRow Hart.clearRow
def call := src.pick Finish.call Hart.call
def upperPC := src.pick (rv_pc% KA.globalAllocChunk [137]) (rv_pc% KA.localAllocChunk [137])
def entry (split : Bool) := if split then splitPC src else exactPC src
def debitRows := code (readTotal src) ++ [(shiftPC src,shiftRow src)] ++ code (commit src)
def callRows := [(clearPC src,clearRow src)] ++ code (call src)
def rows := code (exactPath src ++ splitPath src) ++ debitRows src ++ callRows src ++ Drop.rows

def Safe (base : PAddr) (capacity : Nat) :=
  apart (Insertion.totalPA base capacity) 8 (physical Enlist.table) 8 ∧
  apart (Insertion.totalPA base capacity) 8 (physical (Enlist.table + 32)) 8

theorem size : (rows .hart).length = 45 ∧ ((rows .hart).map Prod.fst).Nodup := by decide +kernel

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (split : Bool) (req : Nat)
    (a sp total base : PAddr) : Binary.Contract GF where
  entry := entry src split
  exitPC := exitPC src
  code := rows src
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t req a sp total base (cap src)⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Finish.At
