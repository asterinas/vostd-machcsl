import M0.Runtime.Kspace.Table.AllocEntry.Spec
import M0.Runtime.Kspace.Table.Claim.Spec

/-! A successful child request returns a physical page in a1. The
descriptor claim uses the parent's level minus one in the high byte
of the metadata word. The low halfword (child count) starts at zero. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Claimed
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

def dest (d : Nat) := Stack.addr d + 8
def metadata (l : BitVec 8) := (l-1).setWidth 64 <<< 24
def data (l : BitVec 8) := (l-1).setWidth 32 <<< 24
def rows := code claim ++ Table.Claim.rows

structure Input (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  tag : s.regs.get 10 = 1
  page : s.regs.get 11 = a
  level : s.regs.get 21 = l.setWidth 64
  space : Walk.StackSpace s.mem
  frame : Slot.Frame b a
  pub : Track.Published (Track.region b) s.mem
  free : Insertion.Released b s.mem a
  room : Room d

structure Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  clear : Clear.Args t a (Stack.addr d)
  data : Word t.mem (Slot.pa b a 0) 4 (Claimed.data l)
  flags : Word t.mem (Table.Claim.flag b a) 2 0
  lock : Has t.mem (Table.Claim.flag b a) 4
  table : Word t.mem (Slot.pa b a 6) 8 Table.Claim.method
  count : Word t.mem (Slot.pa b a 5) 8 1
  unlinked : Word t.mem (Slot.pa b a 7) 8 0
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,14,15,16,17,21] →
    t.regs.get k = s.regs.get k
  writes : ∃ m, Writes s.mem m (Slot.pa b a 0) 64 ∧ Writes m t.mem (physical (dest d)) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) :
    Binary.Contract GF where
  entry := allocReturn
  exitPC := claimReturn
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a d l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.AllocEntry.Claimed
