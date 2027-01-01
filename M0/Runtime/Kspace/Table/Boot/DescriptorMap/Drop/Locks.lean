import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Leaves

/-! Classify the installed subtree by the two runtime levels.
Only the selected guard, the destination and a possible intermediate
node may have their lock byte cleared by this traversal. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes}

def allow (b : BootConfig) (r : FreeRAM) (a parent q : PAddr) : Prop :=
  q = node b r a parent ∨ q = destination b r a parent ∨
    (double b = true ∧ q = Attach.fresh (inventory b r a))

/-- Locks in the active subtree at the instant the destructor is called.
The second-level table is additional only on a two-step descent. -/
structure Locks (b : BootConfig) (m : Memory) (r : FreeRAM) (a parent : PAddr) : Prop where
  root : Cursor.Lock.HeldAt b m (node b r a parent) (livePage b).level
  leaf : Cursor.Lock.HeldAt b m (destination b r a parent) (width b).level
  mid : double b = true → Cursor.Lock.HeldAt b m (Attach.fresh (inventory b r a)) 2
  rootRegion : Memset.Region b.ram (node b r a parent) 4096
  leafRegion : Memset.Region b.ram (destination b r a parent) 4096
  midRegion : double b = true → Memset.Region b.ram (Attach.fresh (inventory b r a)) 4096

theorem shape (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (ne : (width b).tag ≠ (livePage b).tag) :
    (livePage b = .large .second ∧ width b = .base ∧ double b = false) ∨
    (livePage b = .large .third ∧ width b = .large .second ∧ double b = false) ∨
    (livePage b = .large .third ∧ width b = .base ∧ double b = true) := by
  have route := allowed p small region ne
  cases tag : width b with
  | base =>
    rw [tag] at route
    rcases route with root|root
    · exact .inl ⟨root,rfl,by rw [double,root,tag]; decide +kernel⟩
    exact .inr (.inr ⟨root,rfl,by rw [double,root,tag]; decide +kernel⟩)
  | large l =>
    rw [tag] at route
    cases l with
    | second =>
      have root : livePage b = .large .third := route
      exact .inr (.inl ⟨root,rfl,by rw [double,root,tag]; decide +kernel⟩)
    | third | fourth => exact False.elim route

theorem short (ne : (width b).tag ≠ (livePage b).tag) (one : double b = false)
    (r : FreeRAM) (a parent : PAddr) :
    destination b r a parent = Attach.fresh (inventory b r a) := by
  simp only [destination,ite_eq_right ne,one,Bool.false_eq_true,ite_false]

theorem long (ne : (width b).tag ≠ (livePage b).tag) (two : double b = true)
    (r : FreeRAM) (a parent : PAddr) :
    destination b r a parent = Attach.fresh (Attach.spent (inventory b r a)) := by
  simp only [destination,ite_eq_right ne,two,ite_true]

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
