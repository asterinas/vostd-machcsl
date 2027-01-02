import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Step

/-! The history names the physical page backing each child. Its table
is the result of writing those pointers, in order, into the parent. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

variable {c : Chunk}

structure History where
  inv : Cached.Inventory
  table : Bytes
  leaves : List (PAddr × Chunk)

namespace History

def start (inv : Cached.Inventory) : History := ⟨inv,fun _ => 0,[]⟩

def push (hist : History) (c : Chunk) : History :=
  ⟨Attach.spent hist.inv,Attach.page hist.inv c.index hist.table,
    (Attach.fresh hist.inv,c) :: hist.leaves⟩

def size (hist : History) := hist.leaves.length

def allows (hist : History) (root q : PAddr) :=
  q = root ∨ (q ∉ hist.inv.pending.reverse ∧ ∃ c, (q,c) ∈ hist.leaves)

def childAt (hist : History) (b : BootConfig) (m : Memory) (i : Nat) : Prop :=
  ∃ q part, (q,part) ∈ hist.leaves ∧ part.index = i ∧
    Table.Enter.selected hist.table i = Borrow.Encode.encoded q 0 ∧
    Cursor.Lock.HeldAt b m q 1 ∧ q ∉ hist.inv.pending.reverse

structure Prefix (hist : History) (b : BootConfig) (m : Memory) (i : Nat) : Prop where
  size : i = (Chunk.first b).index + hist.size
  written : ∀ j, (Chunk.first b).index ≤ j → j < i → hist.childAt b m j
  vacant : ∀ j, i ≤ j → Table.Enter.selected hist.table j = 0

variable {hist : History}

theorem selected (hist : History) (c : Chunk) (i : Nat) :
    Table.Enter.selected (hist.push c).table i =
      if i = c.index then Borrow.Encode.encoded (Attach.fresh hist.inv) 0
      else Table.Enter.selected hist.table i :=
  PTE.Write.selected hist.table c.index i _

theorem empty (inv : Cached.Inventory) (b : BootConfig) (m : Memory) :
    (start inv).Prefix b m (Chunk.first b).index := by
  refine ⟨?_,fun _ lo hi => (Nat.not_le_of_lt hi lo).elim,fun j _ => Table.Enter.selectedZero j⟩
  rw [show (start inv).size = 0 by rfl,Nat.add_zero]

theorem Prefix.push (h : hist.Prefix b m c.index) (credit : 1 ≤ hist.inv.pending.length)
    (held : Cursor.Lock.HeldAt b o (Attach.fresh hist.inv) 1)
    (away : Attach.fresh hist.inv ∉ (Attach.spent hist.inv).pending.reverse)
    (keep : ∀ j, (Chunk.first b).index ≤ j → j < c.index →
      ∀ q, Attach.fresh hist.inv ≠ q → Cursor.Lock.HeldAt b m q 1 → Cursor.Lock.HeldAt b o q 1) :
    (hist.push c).Prefix b o (c.index+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [show (hist.push c).size = hist.size + 1 by rfl,← Nat.add_assoc,h.size]
  · intro j lo hi
    by_cases hit : j = c.index
    · subst j
      refine ⟨Attach.fresh hist.inv,c,List.mem_cons_self,rfl,?_,held,away⟩
      rw [selected,ite_eq_left rfl]
    have lt : j < c.index := by omega
    obtain ⟨q,part,mem,eq,atQ,lock,rest⟩ := h.written j lo lt
    rw [(Attach.split credit).1,List.mem_reverse,List.mem_cons,not_or] at rest
    refine ⟨q,part,List.mem_cons_of_mem _ mem,eq,?_,keep j lo lt q (Ne.symm rest.1) lock,?_⟩
    · rw [selected,ite_eq_right hit,atQ]
    exact fun member => rest.2 (List.mem_reverse.mp member)
  intro j lo
  rw [selected,ite_eq_right (by omega),h.vacant _ (by omega)]

end History

variable {hist : History}

structure Looping (img : Image) (b : BootConfig) (s : State) (a root word : PAddr)
    (hist : History) (c : Chunk) : Prop where
  valid : Chunk.Valid b c
  rootValue : s.regs.get 8 = Slot.va a 0
  head : Boundary img b s a root word hist.inv c.advance hist.size
  pages : hist.Prefix b s.mem (c.index+1)
  last : Word s.mem (Slot.pa b (hist.leaves.headD (0,c)).1 0) 2 (BitVec.ofNat 16 c.count)


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
