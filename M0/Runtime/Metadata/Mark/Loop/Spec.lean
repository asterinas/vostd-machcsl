import M0.Runtime.Metadata.Mark.Call.Spec
import M0.Runtime.Metadata.Mark.Loop.Code
import M0.Runtime.Metadata.Mark.Select.Proof
import M0.Runtime.Metadata.Inventory.ToRegions

/-! Invariant for the reverse scan. Only the initial record takes the
fast tag check. At the exit the cursor and the flag are dead. -/
namespace M0.Runtime.Metadata.Mark.Loop
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)
open Iris

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

structure StateAt (b : BootConfig) (c : Cursors) (done : List Kind)
    (n : Nat) (first : Bool) (s : State) : Prop where
  stock : Stock b c done s.mem
  sp : s.regs.get 2 = metaSP
  info : s.regs.get 9 = Select.point
  live : 0 < n → Registers s.regs n ∧ s.regs.get 10 = Select.flag first

structure Post (b : BootConfig) (c : Cursors) (done : List Kind)
    (n : Nat) (s t : State) : Prop extends StateAt b c done n false t where
  gp : t.regs.get 3 = s.regs.get 3
  preserved : Preserved s.mem t.mem

abbrev Ready (b : BootConfig) (c : Cursors) (s : State) :=
  StateAt b c [] (layoutFor b).regions.length true s

theorem ready {b : BootConfig} {c : Cursors} {v s : State} (h : Inventory.Completed b c v s) :
    Ready b c s := by
  obtain ⟨u,t,_,post,last⟩ := h.history
  exact ⟨by rw [last.mem]; exact Stock.initial post,last.sp.trans post.sp,
    last.info.trans post.source.info,fun _ => ⟨last.toRegisters,last.first⟩⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (s : State) : Binary.Contract GF where
  entry := Start.loopPC
  exitPC := Start.exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c (finished b) 0 s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Mark.Loop
