import M0.Runtime.Kspace.Pool.BalanceCall.Spec
import M0.Runtime.PadIntegral.Spec
import M0.Runtime.Allocation.Frame

/-! The saved zero guard tag means the global lock is held and
interrupts were disabled at acquisition. Publish the in-lock count
before the release fence and clear the low lock byte. -/
namespace M0.Runtime.Kspace.Pool.Release
open MachCSL M0.Early Allocation Metadata Iris
open Report (Word)
open PadIntegral (Read)

def entry := BalanceCall.returnPC
def publishPC := rv_pc% KA.poolAlloc [197]
def releasePC := rv_pc% KA.poolAlloc [201]
def checkPC := rv_pc% KA.poolAlloc [203]
def exitPC := rv_pc% KA.poolAlloc [206]

def test := rv_sites% KA.poolReturnSnapshot [entry,rv_pc% KA.poolAlloc [144]]
def publish := rv_sites% KA.poolReturnSnapshot [publishPC,releasePC]
def unlock := rv_sites% KA.poolReturnSnapshot [releasePC,checkPC]
def check := rv_sites% KA.poolReturnSnapshot [checkPC,rv_pc% KA.poolAlloc [204]]
def sites := (test ++ publish) ++ (unlock ++ check)
def rows := code sites

theorem size : rows.length = 10 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def lockPA (base : PAddr) := physical (base+8)
def countVA (base : PAddr) := base+8+0x408

structure Layout (base : PAddr) : Prop where
  size : legal base 8 imageBank = true
  byte : legal (base+8) 1 imageBank = true
  sizeLock : apart (physical base) 8 (lockPA base) 4
  sizeCount : apart (physical base) 8 (physical (countVA base)) 8
  lockCount : apart (lockPA base) 1 (physical (countVA base)) 8

structure Ready (s : State) (base total : PAddr) : Prop where
  global : s.regs.get 22 = base
  tag : Read imageBank s.mem (s.regs.get 2+8) 1 0
  guard : Read imageBank s.mem (s.regs.get 2) 8 (base+8)
  count : Read imageBank s.mem (countVA base) 8 total
  size : Has s.mem (physical base) 8
  locked : Word s.mem (lockPA base) 4 1
  layout : Layout base

structure Post (s t : State) (base total : PAddr) : Prop where
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12] → t.regs.get k = s.regs.get k
  published : Word t.mem (physical base) 8 total
  unlocked : Word t.mem (lockPA base) 4 0
  count : Word t.mem (physical (countVA base)) 8 total
  writes : ∃ m, Writes s.mem m (physical base) 8 ∧ Writes m t.mem (lockPA base) 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base total : PAddr) : Binary.Contract GF :=
  Metadata.Borrow.Segment.contract cpu entry exitPC sites s (fun t => Post s t base total)

end M0.Runtime.Kspace.Pool.Release
