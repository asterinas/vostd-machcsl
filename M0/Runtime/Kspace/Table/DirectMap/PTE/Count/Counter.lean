import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Spec
import M0.Runtime.Metadata.Fill.LoadAt

/-! A signed halfword load followed by ADD and SH. The returned
register keeps the extended sum and memory receives its low 16 bits.
The caller supplies the translation of the dynamic descriptor field. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a record dst pte va pa : PAddr}
    {n : BitVec 16}

def loaded (s : State) (n : BitVec 16) := s.set 16 (n.signExtend 64)

def incremented (s : State) (n : BitVec 16) := (loaded s n).set 10 (n.signExtend 64 + 1)

def written (s : State) (pa : PAddr) (n : BitVec 16) : State :=
  ⟨(incremented s n).regs,put pa 2 (n+1) s.mem⟩

theorem incRun (step : s.regs.get 10 = 1) (n : BitVec 16) :
    Early.run incPC (loaded s n) inc imageBank = some (storePC,incremented s n) := by
  have add : s.regs.get 10 + n.signExtend 64 = n.signExtend 64 + 1 := by rw [step,BitVec.add_comm]
  apply Instruction.link (ops := rv_ops% inc) (by kernel_rfl)
  erw [Segment.add (n.signExtend 64 + 1) (by exact add)]
  rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Access cpu cfg K)
include hc image access

theorem update (dyn : Fill.Writable cpu cfg K va pa 2)
    (trans : transSpecA cpu cfg K va (.Load .Data) pa)
    (ptr : s.regs.get 15 = va) (word : Word s.mem pa 2 n) (step : s.regs.get 10 = 1) :
    Binary.path phys K cpu cfg loadPC (s.own cpu) counterRows exitPC ((written s pa n).own cpu) := by
  have address : s.regs.get 15 + (0 : BitVec 12).signExtend 64 = va := by
    rw [ptr]; exact BitVec.add_zero _
  have get := Fill.loadAt cpu hc access (s := s) .lh loadPC load 15 16 0
    address dyn.aligned dyn.ram dyn.physical trans word
  have add := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (incRun step n)
  have set := Fill.storeAt cpu hc access (s := incremented s n) .sh dyn storePC store
    15 10 0 (n+1) address (AllocEntry.Install.lowHalf n) ⟨_,word⟩
  exact (get.append add).append set

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
