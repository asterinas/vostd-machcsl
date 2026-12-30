import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Spec

/-! The exclusive upper index is a ceiling division. The low
address is rounded down. The range proof works for nonaligned
endpoints too, so the prologue can serve recursive release calls. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

def divided (s : State) (r : Slice) :=
  let t := (s.set 12 r.endOffset).set 10 (r.depth.count + 12)
  (t.set 13 (r.depth.word + (-1))).set 21 (BitVec.ofNat 64 r.full)

def rounded (s : State) (r : Slice) :=
  let t := (s.set 12 ((r.depth.word + (-1)) &&& r.endOffset)).set 12 (BitVec.ofNat 64 r.extra)
  ((t.set 13 r.beginOffset).set 21 (BitVec.ofNat 64 r.stop)).set 22 (BitVec.ofNat 64 r.first)

theorem offsetRun (top : s.regs.get 9 = r.high) (base : s.regs.get 11 = r.base)
    (stride : s.regs.get 20 = r.depth.word) (count : s.regs.get 10 = r.depth.count) :
    Early.run offsetPC s offset imageBank = some (roundPC,divided s r) := by
  have diff : s.regs.get 9 - s.regs.get 11 = r.endOffset := by rw [top,base]; rfl
  apply Instruction.link (ops := rv_ops% offset) (by kernel_rfl)
  erw [Steps.sub r.endOffset (by exact diff),
    Steps.addi (r.depth.count + 12) (by exact congrArg (· + 12) count),
    Steps.addi (r.depth.word + (-1)) (by exact congrArg (· + (-1)) stride),
    Steps.alu (BitVec.ofNat 64 r.full) (by exact r.depth.shifted r.endOffset)]
  rfl

private theorem roundAt (ending : s.regs.get 12 = r.endOffset)
    (mask : s.regs.get 13 = r.depth.word + (-1))
    (full : s.regs.get 21 = BitVec.ofNat 64 r.full)
    (count : s.regs.get 10 = r.depth.count + 12)
    (diff : s.regs.get 18 - s.regs.get 11 = r.beginOffset) :
    Early.run roundPC s roundUp imageBank = some (comparePC,rounded s r) := by
  have andEq : s.regs.get 12 &&& s.regs.get 13 = (r.depth.word + (-1)) &&& r.endOffset := by
    rw [ending,mask,BitVec.and_comm]
  have plus : s.regs.get 21 + BitVec.ofNat 64 r.extra = BitVec.ofNat 64 r.stop := by
    rw [full,Slice.stop,BitVec.ofNat_add]
  have shr : r.beginOffset >>> Sail.BitVec.extractLsb (s.regs.get 10) 5 0 =
      BitVec.ofNat 64 r.first := by
    rw [count]
    exact r.depth.shifted r.beginOffset
  apply Instruction.link (ops := rv_ops% roundUp) (by kernel_rfl)
  erw [Segment.mask ((r.depth.word + (-1)) &&& r.endOffset) (by exact andEq),
    Steps.alu (BitVec.ofNat 64 r.extra) (by exact r.tailBit),Steps.sub r.beginOffset (by exact diff),
    Segment.add (BitVec.ofNat 64 r.stop) (by exact plus),
    Steps.alu (BitVec.ofNat 64 r.first) (by exact shr)]
  rfl

theorem roundRun (low : s.regs.get 18 = r.low) (base : s.regs.get 11 = r.base) :
    Early.run roundPC (divided s r) roundUp imageBank =
      some (comparePC,rounded (divided s r) r) := by
  have diff : s.regs.get 18 - s.regs.get 11 = r.beginOffset := by rw [low,base]; rfl
  exact roundAt (s := divided s r) (r := r) rfl rfl rfl rfl diff

theorem compareRun (valid : r.Valid) (s : State) :
    Early.run comparePC (rounded s r) compareSite imageBank = some (indexPC,rounded s r) := by
  apply Instruction.link (ops := rv_ops% compareSite) (by kernel_rfl)
  erw [PadIntegral.branch (dest := finishPC) false (by decide +kernel)
    (by exact r.proceed valid) (by kernel_rfl)]
  rfl

theorem rangeRun (valid : r.Valid) (top : s.regs.get 9 = r.high)
    (base : s.regs.get 11 = r.base) (low : s.regs.get 18 = r.low)
    (stride : s.regs.get 20 = r.depth.word) (count : s.regs.get 10 = r.depth.count) :
    Early.run offsetPC s rangeSites imageBank =
      some (indexPC,rounded (divided s r) r) :=
  Early.run_chain (Early.run_chain (offsetRun top base stride count) (roundRun low base))
    (compareRun valid _)

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
