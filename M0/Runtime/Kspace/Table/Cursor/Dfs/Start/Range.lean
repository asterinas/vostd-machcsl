import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Metadata.Steps

/-! Divide the two relative addresses by the size of one entry.
A nonzero remainder at the upper end contributes one extra entry. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s : State} {r : Slice}

def divided (s : State) (r : Slice) :=
  let t := (s.set 11 r.endOffset).set 12 (r.depth.count + 12)
  (t.set 10 (r.depth.word + (-1))).set 14 (BitVec.ofNat 64 r.full)

def rounded (s : State) (r : Slice) :=
  let t := (s.set 10 ((r.depth.word + (-1)) &&& r.endOffset)).set 10 (BitVec.ofNat 64 r.extra)
  ((t.set 11 r.beginOffset).set 10 (BitVec.ofNat 64 r.stop)).set 11 (BitVec.ofNat 64 r.first)

theorem offsetRun (top : s.regs.get 15 = r.high) (base : s.regs.get 13 = r.base)
    (stride : s.regs.get 22 = r.depth.word) (shift : s.regs.get 10 = r.depth.count) :
    Early.run offsetPC s offset imageBank = some (roundPC,divided s r) := by
  have diff : s.regs.get 15 - s.regs.get 13 = r.endOffset := by rw [top,base]; rfl
  apply Instruction.link (ops := rv_ops% offset) (by kernel_rfl)
  erw [Steps.sub r.endOffset (by exact diff),
    Steps.addi (r.depth.count + 12) (by exact congrArg (· + 12) shift),
    Steps.addi (r.depth.word + (-1)) (by exact congrArg (· + (-1)) stride),
    Steps.alu (BitVec.ofNat 64 r.full) (by exact r.depth.shifted r.endOffset)]
  rfl

private theorem readEnd {t : State}
    (h10 : t.regs.get 10 = r.depth.word + (-1)) (h11 : t.regs.get 11 = r.endOffset)
    (h14 : t.regs.get 14 = BitVec.ofNat 64 r.full) (h12 : t.regs.get 12 = r.depth.count + 12)
    (sub : t.regs.get 9 - t.regs.get 13 = r.beginOffset) :
    Early.run roundPC t roundUp imageBank = some (comparePC,rounded t r) := by
  have masked : t.regs.get 10 &&& t.regs.get 11 = (r.depth.word + (-1)) &&& r.endOffset := by rw [h10,h11]
  have plus : BitVec.ofNat 64 r.extra + t.regs.get 14 = BitVec.ofNat 64 r.stop := by
    rw [h14,Slice.stop,BitVec.ofNat_add,BitVec.add_comm]
  have shr : r.beginOffset >>> Sail.BitVec.extractLsb (t.regs.get 12) 5 0 = BitVec.ofNat 64 r.first := by
    rw [h12]
    exact r.depth.shifted r.beginOffset
  apply Instruction.link (ops := rv_ops% roundUp) (by kernel_rfl)
  erw [Segment.mask ((r.depth.word + (-1)) &&& r.endOffset) (by exact masked),
    Steps.alu (BitVec.ofNat 64 r.extra) (by exact r.tailBit),
    Steps.sub r.beginOffset (by exact sub),
    Segment.add (BitVec.ofNat 64 r.stop) (by exact plus),
    Steps.alu (BitVec.ofNat 64 r.first) (by exact shr)]
  rfl

theorem roundRun (bot : s.regs.get 9 = r.low) (base : s.regs.get 13 = r.base) :
    Early.run roundPC (divided s r) roundUp imageBank =
      some (comparePC,rounded (divided s r) r) := by
  have diff : s.regs.get 9 - s.regs.get 13 = r.beginOffset := by rw [bot,base]; rfl
  exact readEnd (t := divided s r) (r := r) rfl rfl rfl rfl diff

theorem compareRun (h : r.Valid) (s : State) :
    Early.run comparePC (rounded s r) compareSite imageBank = some (indexPC,rounded s r) := by
  apply Instruction.link (ops := rv_ops% compareSite) (by kernel_rfl)
  erw [PadIntegral.branch (dest := returnPC) false (by decide +kernel)
    (by exact r.proceed h) (by kernel_rfl)]
  rfl

theorem rangeRun (valid : r.Valid) (top : s.regs.get 15 = r.high)
    (base : s.regs.get 13 = r.base) (bot : s.regs.get 9 = r.low)
    (stride : s.regs.get 22 = r.depth.word) (shift : s.regs.get 10 = r.depth.count) :
    Early.run offsetPC s rangeSites imageBank =
      some (indexPC,rounded (divided s r) r) :=
  Early.run_chain (Early.run_chain (offsetRun top base stride shift) (roundRun bot base))
    (compareRun valid _)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
