import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Index
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Push

/-! A valid slice always has a remaining entry, so the compiler's
saturating subtraction agrees with the natural entry count. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}


def bounded (s : State) (r : Slice) :=
  let i := Enter.ord r.first
  let t := (s.set 12 1).set 20 (i * r.depth.word + r.base)
  let t := (t.set 12 (-1)).set 24 (r.depth.word * (i+1) + r.base)
  (t.set 25 (Enter.ord (512 - r.first))).set 26 (Enter.ord (r.stop - r.first))

theorem limitsRun (h : r.Valid)
    (left : s.regs.get 15 = Enter.ord (512 - r.first))
    (first : s.regs.get 11 = Enter.ord r.first) (stop : s.regs.get 10 = Enter.ord r.stop)
    (lo : s.regs.get 20 = Enter.ord r.first * r.depth.word)
    (hi : s.regs.get 24 = r.depth.word * (Enter.ord r.first + 1))
    (start : s.regs.get 13 = r.base) :
    Early.run limitPC s limits imageBank = some (maskPC,bounded s r) := by
  have test : (if (s.regs.get 15).ult 513 then 1 else 0 : PAddr) = 1 := by
    rw [left,ite_eq_left]
    simp only [BitVec.ult_iff_toNat_lt,Enter.ord,BitVec.toNat_ofNat,show (513 : PAddr).toNat = 513 by rfl]
    omega
  have low : s.regs.get 20 + s.regs.get 13 = Enter.ord r.first * r.depth.word + r.base := by
    rw [lo,start]
  have high : s.regs.get 24 + s.regs.get 13 = r.depth.word * (Enter.ord r.first + 1) + r.base := by
    rw [hi,start]
  have rem : (-1 : PAddr) &&& s.regs.get 15 = Enter.ord (512 - r.first) := by
    rw [left]
    exact BitVec.allOnes_and
  have count : s.regs.get 10 - s.regs.get 11 = Enter.ord (r.stop - r.first) := by
    rw [stop,first,subWord (Nat.le_of_lt (Slice.indices h).1)]
  apply Instruction.link (ops := rv_ops% limits) (by kernel_rfl)
  erw [Steps.alu 1 (by exact test),
    Segment.add (Enter.ord r.first * r.depth.word + r.base) (by exact low),Steps.sub (-1),
    Segment.add (r.depth.word * (Enter.ord r.first + 1) + r.base) (by exact high),
    Segment.mask (Enter.ord (512 - r.first)) (by exact rem),
    Steps.sub (Enter.ord (r.stop - r.first)) (by exact count)]
  rfl

def masked (s : State) :=
  ((s.set 10 (BitVec.ofInt 64 (-1048576))).set 27 (-1)).set 10 ppnMask

def spilled (s : State) (d : Nat) : State :=
  ⟨s.regs.set 27 Setup.metaBase,put (physical (sp d + 8)) 8 ppnMask s.mem⟩

theorem maskRun (s : State) :
    Early.run maskPC s mask imageBank = some (spillPC,masked s) := by
  apply Instruction.link (ops := rv_ops% mask) (by kernel_rfl)
  erw [core 10 (BitVec.ofInt 64 (-1048576)),literal (-1),Segment.shr ppnMask]
  rfl

theorem spillRun (room : Room d) (stack : s.regs.get 2 = sp d) (space : Walk.StackSpace s.mem)
    (mask : s.regs.get 10 = ppnMask) (bias : s.regs.get 27 = -1) :
    Early.run spillPC s spill imageBank = some (exitPC,spilled s d) := by
  have slot := room.slot 8
  have shift : s.regs.get 27 <<< 45 = Setup.metaBase := by rw [bias]; rfl
  apply Instruction.link (ops := rv_ops% spill) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 8) slot.1.1 (space slot.1.2) ppnMask
    (by exact congrArg (· + 8) stack) (by exact mask),Segment.shl Setup.metaBase
    (by exact shift),Steps.jump exitPC]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
