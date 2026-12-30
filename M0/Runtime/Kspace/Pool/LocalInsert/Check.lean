import M0.Runtime.Kspace.Pool.LocalInsert.Select
import M0.Runtime.FrameAllocator.Insertion.ReadTag
import M0.Runtime.FrameAllocator.Insertion.Issue

/-! Both ID allocation sites of the local monomorphization use
the shared atomic counter. A tracked buddy may belong to another
order or to the global pool. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion
open Report (Word)

def probeIssue : Issue.Code where
  setup := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [62],rv_pc% KA.localInsertChunk [65]]
  amo := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [65]]
  check := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [66],rv_pc% KA.localInsertChunk [69]]
  failOff := 0x1e6

def insertIssue : Issue.Code where
  setup := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [121],rv_pc% KA.localInsertChunk [124]]
  amo := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [124]]
  check := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [125],rv_pc% KA.localInsertChunk [128]]
  failOff := 0x1ac

theorem probeLinked : Issue.Linked (entry+170) probeIssue := by
  constructor
  · intro s; kernel_rfl
  all_goals first | kernel_rfl | decide +kernel

theorem insertLinked : Issue.Linked (entry+326) insertIssue := by
  constructor
  · intro s; kernel_rfl
  all_goals first | kernel_rfl | decide +kernel

namespace Check

def compare := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [60],rv_pc% KA.localInsertChunk [62]]
def store := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [69],rv_pc% KA.localInsertChunk [71]]
def reached (b : BootConfig) (lo : PAddr) (k : Nat) :=
  k != 17 && Inspect.active b lo k

def approach (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if k = 17 then maximal else selectSites k ++ Inspect.approach inspect b lo k

def trace (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if reached b lo k then code (approach b lo k) ++ Inspect.inspectRows entry inspect
  else code (approach b lo k)

def allocate := Issue.rows (entry+170) probeIssue ++ code store

def route (b : BootConfig) (lo : PAddr) (k : Nat) (old : PAddr) :=
  if reached b lo k then trace b lo k ++ (if old = 0 then allocate else code compare)
  else trace b lo k

def rows := code (maximal ++ selectPool ++ inspect.locate ++ inspect.status) ++
  Inspect.inspectRows entry inspect ++ code compare ++ allocate

def issued (b : BootConfig) (lo : PAddr) (k : Nat) (old : PAddr) :=
  reached b lo k && decide (old = 0)

def idOf (old source : PAddr) := if old = 0 then source else old

structure Ready (b : BootConfig) (s : State) (lo base sp : PAddr) (k : Nat)
    (old source : PAddr) : Prop extends Select.Inputs s base k where
  ptr : s.regs.get 2 = sp
  cursor : s.regs.get 9 = Unused.cursor lo
  size : s.regs.get 19 = Buddy.size k
  frame : Slot.Frame b lo
  pub : Track.Published (Track.region b) s.mem
  space : Walk.StackSpace s.mem
  stack : Insertion.Stack sp
  table : Table base 18
  tag : k ≠ 17 → Probe.Different b s.mem lo k (idOf old source)
  label : Word s.mem (field base k 24) 8 old
  count : Word s.mem ListId.counter 8 source
  safe : old = 0 → source.toNat < 2^63-1

structure Post (s t : State) (base sp : PAddr) (k : Nat)
    (old source : PAddr) (issued : Bool) : Prop where
  keeps : Probe.Keeps s t
  label : Word t.mem (field base k 24) 8 (if issued then source else old)
  count : Word t.mem ListId.counter 8 (if issued then source+1 else source)
  trace : ∃ m n, Writes s.mem m (physical (dst sp)) 16 ∧ Writes m n ListId.counter 8 ∧
    Writes n t.mem (field base k 24) 8

end Check
end M0.Runtime.Kspace.Pool.LocalInsert
