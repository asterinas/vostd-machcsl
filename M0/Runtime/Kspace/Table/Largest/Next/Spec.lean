import M0.Runtime.Kspace.Table.Largest.Next.Code
import M0.Runtime.Kspace.Table.Largest.Spec
import M0.Runtime.Kspace.Table.DirectMap.Choose.Link
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Link

/-! Independent physical and virtual addresses are retained by the
selected request. The chosen width fits the remaining interval and
respects both alignments. -/
namespace M0.Runtime.Kspace.Table.Largest.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

open Iris

structure ReadyAt (site : Site) (s : State) (d : Nat) (pa va n : PAddr) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  room : Cursor.Room d
  iter : Iterator s.mem (d+site.offset) pa va n
  fit : Page.base.Fits pa va n
  nonzero : va ≠ 0

structure PostAt (c : Mapper) (s t : State) (d : Nat) (pa va n : PAddr) : Prop where
  trace : ∃ u, Invoke.Next.ReadyAt c u d pa va n (largest pa va n) ∧
    Invoke.Next.PostAt c u t d pa va n (largest pa va n) ∧
    u.mem = s.mem ∧ u.regs.get 3 = s.regs.get 3
  root : t.regs.get 8 = s.regs.get 8

theorem rootKept {c : Mapper} {l : Page} (sent : Invoke.Next.PostAt c u t d pa va n l)
    (bounds : savedBounds u = savedBounds s) : t.regs.get 8 = s.regs.get 8 :=
  (sent.keeps 8 (by cases c <;> decide)).trans (congrArg (fun x => x.2.2) bounds)

abbrev Ready := ReadyAt .descriptors
abbrev Post := PostAt .descriptors

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (site : Site) (s : State) (d : Nat) (pa va n : PAddr) : Binary.Contract GF where
  entry := entryAt site
  exitPC := exitPC
  code := rowsAt site
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt site.mapper s t d pa va n⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) := contractAt (GF := GF) cpu .descriptors

end M0.Runtime.Kspace.Table.Largest.Next
