import M0.Runtime.Metadata.Mark.Select.Code
import M0.Runtime.Metadata.Mark.Start.Spec
import M0.Runtime.Metadata.Track.Spec
import M0.Runtime.Metadata.Scan.Route

/-! Inspect one region from the end of the published array. At the
lower tracking bound the walk may terminate without a table jump. -/
namespace M0.Runtime.Metadata.Mark.Select
open MachCSL M0.Early M0.Regions.Normalize Borrow PadIntegral Allocation

def point := Track.startBase
def stop (x : Region) := x.start + x.size
def dest (a : PAddr) (x : Region) := if a < stop x then target x.tag else Start.exitPC
def flag (first : Bool) : PAddr := if first then 0 else 1

structure Record (m : Memory) (j : Nat) (x : Region) : Prop where
  start : Read imageBank m (cursor j) 8 x.start
  size : Read imageBank m (cursor j + 8) 8 x.size
  tag : Read imageBank m (cursor j + 16) 1 x.tag

structure Ready (j : Nat) (a : PAddr) (x : Region) (first : Bool) (s : State)
    : Prop extends Registers s.regs (j+1) where
  firstRow : first → x.tag = 8 ∧ a < stop x
  flag : s.regs.get 10 = Select.flag first
  info : s.regs.get 9 = point
  record : Record s.mem j x
  lower : Read imageBank s.mem (point + Track.startOffset.signExtend 64) 8 a
  jump : Jump s.mem
  known : x.tag ∈ [1,4,5,8]

structure Loaded (j : Nat) (a : PAddr) (x : Region) (t : State) : Prop
    extends Registers t.regs j where
  lo : t.regs.get 11 = x.start
  hi : t.regs.get 12 = stop x
  lower : t.regs.get 14 = a

structure Post (j : Nat) (a : PAddr) (x : Region) (s t : State) : Prop where
  sp : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3
  info : t.regs.get 9 = point
  mem : t.mem = s.mem
  active : a < stop x → Loaded j a x t

open Iris
def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (j : Nat) (a : PAddr) (x : Region) (s : State) : Binary.Contract GF :=
  Segment.contract cpu Start.loopPC (dest a x) sites s (Post j a x s)

end M0.Runtime.Metadata.Mark.Select
