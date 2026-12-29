import M0.Runtime.FrameAllocator.Probe.Code
import M0.Runtime.FrameAllocator.ListId.Spec
import M0.Runtime.FrameAllocator.Enlist.Spec

namespace M0.Runtime.FrameAllocator.Probe
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Iris
open Report (Word)

def field (k : Nat) := physical (Buddy.buddyVA k + 24)

structure Inputs (s : State) (lo : PAddr) (k : Nat) : Prop where
  sp : s.regs.get 2 = Insert.sp
  pool : s.regs.get 8 = Buddy.set
  cursor : s.regs.get 9 = Unused.cursor lo
  order : s.regs.get 18 = BitVec.ofNat 64 k
  size : s.regs.get 19 = Buddy.size k
  set : s.regs.get 27 = Buddy.set
  small : k < 32
  aligned : lo.toNat % 4096 = 0

/-- The buddy may be untracked, unlinked or owned by another list. -/
def Different (b : BootConfig) (m : Memory) (lo : PAddr) (k : Nat) (id : PAddr) : Prop :=
  Slot.Frame b (Buddy.buddyAddr lo k) →
    ∃ v, Word m (Slot.pa b (Buddy.buddyAddr lo k) 7) 8 v ∧ v ≠ id

structure Search (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) (id : PAddr) : Prop
    extends Inputs s lo k where
  pub : Track.Published (Track.region b) s.mem
  space : Walk.StackSpace s.mem
  tag : Different b s.mem lo k id

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) (id : PAddr) : Prop
    extends Search b s lo k id where
  vacant : Word s.mem (field k) 8 0
  counter : Word s.mem ListId.counter 8 id
  safe : id.toNat < 2^63-1

def Keeps (s t : State) :=
  ∀ i ∈ ([2,3,9,19,27] : List (BitVec 5)), t.regs.get i = s.regs.get i

/-- Until the ID assignment or the comparison, the only writes are
    to the caller's result buffer. -/
structure Checked (s t : State) (k : Nat) (id owner : PAddr) (reached : Bool) : Prop where
  keeps : Keeps s t
  writes : Writes s.mem t.mem (physical Insert.dst) 16
  compared : reached = true →
    t.regs.get 8 = Buddy.buddyVA k ∧ t.regs.get 11 ≠ id ∧ t.regs.get 12 = owner

def target (reached : Bool) (owner : PAddr) :=
  if reached then if owner = 0 then ListId.entry .probe else comparePC else exitPC

structure Post (s t : State) (k : Nat) (id : PAddr) (issued : Bool) : Prop where
  keeps : Keeps s t
  ident : Word t.mem (field k) 8 (if issued then id else 0)
  counter : Word t.mem ListId.counter 8 (if issued then id+1 else id)
  trace : ∃ m n,
    Writes s.mem m (physical Insert.dst) 16 ∧ Writes m n ListId.counter 8 ∧ Writes n t.mem (field k) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) (id : PAddr) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := route b lo k
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t k id (assigned b lo k)⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Probe
