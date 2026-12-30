import M0.Runtime.Kspace.Pool.Release.Spec
import M0.Runtime.Kspace.Pool.Save.Spec

/-! Drop the CPU-local pool borrow before restoring the caller's
frame. The tag and payload are forwarded independently of the exit
status. The caller still owns the separate page-cache borrow. -/
namespace M0.Runtime.Kspace.Pool.Return
open MachCSL M0.Early Allocation Metadata Iris
open PadIntegral (Read)
open Report (Word)

def entry := Release.exitPC
def popPC := rv_pc% KA.poolAlloc [211]
def exitPC (r : RegMap) := jumpPc (r.get 1)
def drop := rv_sites% KA.poolReturnSnapshot [entry,popPC]
def pop := rv_sites% KA.poolReturnSnapshot [popPC,rv_pc% KA.poolAlloc [221]]
def sites := drop ++ pop
def rows := code sites

theorem size : rows.length = 15 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def slotVA (sp : PAddr) (slot : BitVec 5 × BitVec 12) := sp + slot.2.signExtend 64

structure Ready (r : RegMap) (s : State) (pool : PAddr) : Prop where
  sp : s.regs.get 2 = r.get 2 + frameShift
  ptr : s.regs.get 21 = pool
  held : Read imageBank s.mem pool 8 (-1)
  saved : ∀ x ∈ Save.slots, Read imageBank s.mem (slotVA (s.regs.get 2) x) 8 (r.get x.1)
  disjoint : ∀ x ∈ Save.slots, apart (physical pool) 8
    (physical (slotVA (s.regs.get 2) x)) 8

structure Post (r : RegMap) (s t : State) (pool : PAddr) : Prop where
  tag : t.regs.get 10 = s.regs.get 19
  addr : t.regs.get 11 = s.regs.get 20
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22], t.regs.get k = r.get k
  keeps : ∀ k ∈ [4,5,6,7,13,14,15,16,17,23,24,25,26,27,28,29,30,31],
    t.regs.get k = s.regs.get k
  released : Word t.mem (physical pool) 8 0
  writes : Writes s.mem t.mem (physical pool) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (pool : PAddr) : Binary.Contract GF :=
  Metadata.Borrow.Segment.contract cpu entry (exitPC r) sites s (fun t => Post r s t pool)

end M0.Runtime.Kspace.Pool.Return
