import M0.Runtime.Kspace.Cache.Batch.Code
import M0.Runtime.FrameAllocator.Add.Counter
import M0.Runtime.FrameAllocator.Current.Link

/-! Account for the page returned to the caller. The per-CPU counter
tracks allocations to clients. It is distinct from the byte count in
the global pool and is updated by AMOADD.D with a negative delta. -/
namespace M0.Runtime.Kspace.Cache.Debit
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def entry := Batch.chargePC
def resumePC := rv_pc% KA.frameAlloc [137]
def primaryPC := rv_pc% KA.frameAlloc [155]
def atomicPC := rv_pc% KA.frameAlloc [158]
def restorePC := rv_pc% KA.frameAlloc [159]
def exitPC := Batch.checkPC

def call := rv_sites% KA.poolCacheSnapshot [entry,resumePC]
def test := rv_sites% KA.poolCacheSnapshot [resumePC,rv_pc% KA.frameAlloc [139]]
def primary := rv_sites% KA.poolCacheSnapshot [primaryPC,atomicPC]
def atomic := rv_row% KA.poolCacheSnapshot [atomicPC]
def restore := rv_sites% KA.poolCacheSnapshot [restorePC,exitPC]
def before := code call ++ Current.rows
def update := code (test ++ primary) ++ [(atomicPC,atomic)]
def rows := before ++ update ++ code restore
def extra := code call ++ update ++ code restore

theorem length : extra.length = 12 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

structure Ready (s : State) (bytes old : PAddr) : Prop where
  gp : s.regs.get 3 = KA.cpuLocal
  amount : s.regs.get 8 = bytes
  current : Word s.mem (KA.highPA KA.currentCpu) 4 0
  counter : Word s.mem Feed.counter 8 old

structure Post (s t : State) (bytes old : PAddr) : Prop where
  tag : t.regs.get 10 = s.regs.get 10
  payload : t.regs.get 11 = s.regs.get 11
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,18,19] → t.regs.get k = s.regs.get k
  counter : Word t.mem Feed.counter 8 (old - bytes)
  writes : Writes s.mem t.mem Feed.counter 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (bytes old : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t bytes old⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Cache.Debit
