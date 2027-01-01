import M0.Runtime.Kspace.Table.DirectMap.Check.Code
import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.Kspace.Table.DirectMap.Page
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Spec
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! The cursor level selects a guard. The current virtual address then
selects a slot in the guarded page, whose valid bit determines the branch.
The first request specializes this to root slot 256 or child slot zero. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Cursor (wide)
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {b : BootConfig} {a root child limit : PAddr}
    {out : Output} {d : Nat}

def idx (limit : PAddr) : Nat := if wide limit then 256 else 0
def exitPC (limit : PAddr) := if wide limit then presentPC else vacantPC
def amount (limit : PAddr) := (first limit).factor + 3
def shiftedAt (limit va : PAddr) := va >>> Sail.BitVec.extractLsb (amount limit) 5 0
abbrev shifted (limit : PAddr) := shiftedAt limit (direct 0)

def Lookup (b : BootConfig) (a child : PAddr) (out : Output) (limit : PAddr) : Prop :=
  if wide limit then Memset.Region b.ram a 4096 ∧ Enter.selected out.page 256 &&& 1 = 1
  else Memset.Region b.ram child 4096 ∧ child ∈ out.cache.used

def offset (limit : PAddr) := BitVec.ofNat 64 (16 * Cursor.New.Pack.selected limit)
def guardVA (limit : PAddr) (d : Nat) := Stack.addr d + 48 + offset limit

def slotOffset (l : Page) := (l.tag + (-1)) <<< 4
def guardAt (l : Page) (d : Nat) := Stack.addr d + 48 + slotOffset l
def shiftedLevel (l : Page) (va : PAddr) := va >>> Sail.BitVec.extractLsb (l.factor + 3) 5 0

/-- A cursor can be read at the initial level or after publishing a child.
A load only needs the active guard, its descriptor and the current VA. -/
structure Fields (m : Memory) (a base : PAddr) (l : Page) (va : PAddr) : Prop where
  active : Read imageBank m (base + slotOffset l) 8 1
  descriptor : Read imageBank m (base + slotOffset l + 8) 8 (Slot.va a 0)
  start : Read imageBank m (base + 80) 8 va

abbrev Guard (m : Memory) (a : PAddr) (d : Nat) := Fields m a (Stack.addr d + 48)

theorem validLevel (l : Page) : bcond .BLTU 3 (l.tag + (-1)) = false := by
  cases l with
  | base => decide +kernel
  | large x => cases x <;> decide +kernel

theorem firstGuard (limit : PAddr) (d : Nat) : guardAt (.large (first limit)) d = guardVA limit d := by
  unfold guardAt first guardVA offset Cursor.New.Pack.selected
  split <;> rfl

theorem slotAt {l : Page} {g : Cursor.New.Pack.Guard} (tag : l.tag = g.level) :
    slotOffset l = BitVec.ofNat 64 (16 * g.index) := by
  rw [slotOffset,tag]
  rcases g.cases with rfl|rfl|rfl|rfl <;> rfl

theorem Guard.ofObjectAt {m : Memory} {src lo hi va : PAddr} {g : Cursor.New.Pack.Guard} {l : Page}
    (obj : Cursor.New.Return.ObjectAt m a d src lo hi g (Stack.addr d + 48) va)
    (tag : l.tag = g.level) : Guard m a d l va := by
  have live := obj.tags g.index g.bound
  rw [Cursor.New.Pack.Guard.tag,ite_eq_left rfl] at live
  refine ⟨?_,?_,obj.start⟩
  · rw [slotAt tag]; exact live
  rw [slotAt tag,BitVec.add_assoc,show (8 : PAddr) = BitVec.ofNat 64 8 by rfl,
    ← BitVec.ofNat_add]
  exact obj.guard

theorem Guard.ofObject {m : Memory} {va : PAddr}
    (obj : Cursor.New.Return.Object m a limit d (Stack.addr d + 48) va) :
    Guard m a d (.large (first limit)) va :=
  ofObjectAt obj (by
    change _ = Cursor.level limit
    unfold first Cursor.level
    split <;> rfl)

structure ReadyFor (s : State) (l : Page) (d : Nat) : Prop where
  cursor : s.regs.get 8 = Stack.addr d + 48
  level : s.regs.get 21 = l.tag
  factor : s.regs.get 20 = l.factor
  bias : s.regs.get 22 = Clear.delta

structure Ready (s : State) (limit : PAddr) (d : Nat) : Prop where
  cursor : s.regs.get 8 = Stack.addr d + 48
  level : s.regs.get 21 = Cursor.level limit
  factor : s.regs.get 20 = (first limit).factor
  bias : s.regs.get 22 = Clear.delta

theorem Ready.initial (h : Ready s limit d) : ReadyFor s (.large (first limit)) d := by
  refine ⟨h.cursor,?_,h.factor,h.bias⟩
  rw [h.level,Cursor.level,first]
  split <;> rfl

structure Checked (s t : State) (l : Page) (i : Nat) (present : Bool) : Prop where
  tag : t.regs.get 10 = if present then 1 else 0
  offset : t.regs.get 11 = Enter.offset i
  shift : t.regs.get 20 = l.factor + 3
  order : t.regs.get 21 = l.tag + (-1)
  keeps : ∀ k : BitVec 5, k ∉ [10,11,20,21] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

abbrev PostAt (s t : State) (limit : PAddr) := Checked s t (.large (first limit))

abbrev Post (s t : State) (limit : PAddr) := PostAt s t limit (idx limit) (wide limit)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (real : BootImage) (a limit : PAddr) (out : Output) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC limit
  code := rows
  pre := iprop(s.own cpu ∗ Cursor.Dfs.Root.owned real a out)
  post := iprop% ∃ t : State, ⌜Post s t limit⌝ ∗ t.own cpu ∗ Cursor.Dfs.Root.owned real a out

end M0.Runtime.Kspace.Table.DirectMap.Check
