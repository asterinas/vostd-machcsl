import M0.Runtime.Kspace.Table.Cursor.New.Pack.Code
import M0.Runtime.Kspace.Table.Cursor.Lock.Enter

/-! The return value contains exactly one live guard. The payloads
of inactive variants are arbitrary words previously on the stack. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

def selected (limit : PAddr) : Nat := if wide limit then 3 else 2
def active (limit : PAddr) (i : Nat) : PAddr := if i = selected limit then 1 else 0

/-- The temporary array contains four tag/payload pairs. The ISA
indexes them by subtracting one from the level in s0. -/
structure Guard where
  index : Nat
  bound : index < 4
  level : PAddr
  position : level = BitVec.ofNat 64 (index + 1)

def Guard.atIndex (i : Nat) (valid : i < 4 := by decide) : Guard :=
  ⟨i,valid,BitVec.ofNat 64 (i+1),rfl⟩

theorem Guard.cases (g : Guard) :
    g = atIndex 0 ∨ g = atIndex 1 ∨ g = atIndex 2 ∨ g = atIndex 3 := by
  obtain ⟨i,hi,_,rfl⟩ := g
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl|rfl|rfl|rfl <;> simp [atIndex]

def Guard.tag (g : Guard) (i : Nat) : PAddr := if i = g.index then 1 else 0

def Guard.register (g : Guard) := BitVec.ofNat 5 (10 + (2*g.index+1))

def directGuard (limit : PAddr) : Guard :=
  ⟨selected limit,by unfold selected; split <;> decide,Cursor.level limit,
    by unfold Cursor.level selected; split <;> rfl⟩

structure ReadyAt (s : State) (a : PAddr) (d : Nat) (source hi : PAddr) (g : Guard) : Prop where
  layout : Layout d
  stack : s.regs.get 2 = sp d
  level : s.regs.get 8 = g.level
  descriptor : s.regs.get 22 = Slot.va a 0
  locals : FrameArgs s.mem d source hi
  space : Walk.StackSpace s.mem

abbrev Ready (s : State) (a limit : PAddr) (d : Nat) :=
  ReadyAt s a d Cursor.location (direct limit) (directGuard limit)

structure PostAt (s t : State) (a : PAddr) (d : Nat) (source hi : PAddr) (g : Guard) : Prop where
  stack : t.regs.get 2 = sp d
  level : t.regs.get 8 = g.level
  output : t.regs.get 5 = Stack.addr d + 208
  locals : FrameArgs t.mem d source hi
  space : Walk.StackSpace t.mem
  keeps : ∀ k : BitVec 5, k ∉ [5,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem (physical (sp d + 64)) 64
  result : ∀ i < 4, t.regs.get (BitVec.ofNat 5 (10 + 2 * i)) = g.tag i
  descriptor : t.regs.get g.register = Slot.va a 0

abbrev Post (s t : State) (a limit : PAddr) (d : Nat) :=
  PostAt s t a d Cursor.location (direct limit) (directGuard limit)

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (source hi : PAddr) (g : Guard) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry exitPC sites s (fun t => PostAt s t a d source hi g)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a limit : PAddr) (d : Nat) : Binary.Contract GF :=
  contractAt cpu s a d Cursor.location (direct limit) (directGuard limit)

end M0.Runtime.Kspace.Table.Cursor.New.Pack
