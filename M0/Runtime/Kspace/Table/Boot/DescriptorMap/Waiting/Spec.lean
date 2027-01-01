import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Missing

/-! The kernel image has its own level-three page at root slot 511.
Track that idle page by its original position in allocation order.
Appending newer children leaves earlier positions unchanged. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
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

variable {n m o : Memory} {addr q fresh : PAddr} {j k : Nat} {xs : List PAddr}

abbrev TableRoot (m : Memory) (a : PAddr) :=
  Word m (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0)

def KernelSlot (inv : Cached.Inventory) (q : PAddr) := inv.used.reverse[255]? = some q

theorem KernelSlot.unique {q' : PAddr} (slot : KernelSlot inv q) (alt : KernelSlot inv q') :
    q = q' := Option.some.inj (slot.symm.trans alt)

theorem KernelSlot.spend (h : KernelSlot inv q) (k : Nat) : KernelSlot (Cached.spend inv k) q := by
  induction k generalizing inv with
  | zero => exact h
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · exact h
    rw [Cached.spend]
    apply ih
    change used.reverse[255]? = some q at h
    change (a :: used).reverse[255]? = some q
    rw [List.reverse_cons,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
    exact h

/-- The next cursor needs the root address in the caller frame, and
a separate idle child. -/
structure Waiting (b : BootConfig) (m : Memory) (a child : PAddr) (inv : Cached.Inventory) : Prop where
  root : TableRoot m a
  page : ∃ q, KernelSlot inv q ∧ child ≠ q ∧ q ∉ inv.pending ∧ IdleChild b m q

def KeepsIdle (b : BootConfig) (m n : Memory) (child fresh : PAddr) :=
  ∀ {q}, child ≠ q → fresh ≠ q → IdleChild b m q → IdleChild b n q

namespace Waiting

theorem same (h : Waiting b m a child inv) (root : TableRoot n a)
    (save : ∀ {q}, child ≠ q → IdleChild b m q → IdleChild b n q) :
    Waiting b n a child inv := by
  obtain ⟨q,index,ne,away,idle⟩ := h.page
  exact ⟨root,q,index,ne,away,save ne idle⟩

theorem stack (h : Waiting b m a child inv) (p : Plan b) (edit : Writes m n addr k)
    (high : addr.toNat + k ≤ initStackPA.toNat + initStackSize)
    (gap : apart addr k (physical (Stack.addr cursorDepth)) 8 := by decide +kernel) :
    Waiting b n a child inv :=
  h.same (edit.keep h.root gap)
    (fun _ idle => idle.below p edit (Nat.le_trans high Cursor.Dfs.Root.stackBelow))

theorem spend (h : Waiting b m a child inv) (root : TableRoot n a)
    (head : inv.pending = fresh :: xs) (save : KeepsIdle b m n child fresh) :
    Waiting b n a fresh (Cached.spend inv 1) := by
  obtain ⟨q,index,ne,away,idle⟩ := h.page
  have diff : fresh ≠ q := by
    intro eq
    apply away
    rw [head,eq]
    exact .head _
  refine ⟨root,q,index.spend 1,diff,?_,save ne diff idle⟩
  rw [Cached.spend_pending]
  exact fun hit => away (List.mem_of_mem_drop hit)

theorem previous {other : PAddr} {prev : Cached.Inventory}
    (h : Waiting b m a child (Cached.spend prev 1)) (old : Waiting b o a other prev) :
    Waiting b m a other (Cached.spend prev 1) := by
  obtain ⟨q,index,_,away,idle⟩ := h.page
  obtain ⟨v,prior,ne,_⟩ := old.page
  have eq := index.unique (prior.spend 1)
  subst q
  exact ⟨h.root,v,index,ne,away,idle⟩

end Waiting


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
