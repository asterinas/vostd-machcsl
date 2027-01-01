import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Release
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Inventory
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Finish

/-! Establish that releasing live locks cannot touch a cached page.
The same proof recovers the idle kernel child for every mapping case. -/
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

theorem Mapping.away (h : Mapping img b s t r a x word parent)
    (ready : Destination img b t u r a word parent) :
    ∀ q, Drop.allow b r a parent q → q ∉ (balance b r a).pending.reverse := by
  intro q active
  rcases active with rfl | rfl | ⟨two,rfl⟩
  · exact ready.parentAway
  · exact ready.away
  obtain ⟨top,bottom⟩ := of_decide_eq_true two
  have diff : (width b).tag ≠ (livePage b).tag := by rw [top,bottom]; decide +kernel
  have prior := h.request.supply
  have active := (Attach.freshAt prior.usable (Nat.le_trans (by decide) prior.enough)).2
  simp only [balance,ite_eq_right diff,two,ite_true]
  intro hit
  change Attach.fresh (inventory b r a) ∈ (Cached.spend (Attach.spent (inventory b r a)) 1).pending.reverse at hit
  rw [List.mem_reverse, Cached.spend_pending] at hit
  exact active (List.mem_reverse.mpr (List.mem_of_mem_drop hit))

theorem Result.prepared (h : Result img b s z r a x word parent)
    (last : (following b).bytes = 0) :
    ∃ v active, (Plan b → Carry img b v.mem a word (leftover b r a)) ∧
      (∀ q, active q → q ∉ (leftover b r a).pending.reverse) ∧
      Drop.Cleaned b v z (node b r a parent) active := by
  obtain ⟨v,first,out⟩ := h.trace
  by_cases go : Chain.eligible b = true
  · rw [following,ite_eq_left go] at last
    rw [ite_eq_left go] at out
    obtain ⟨u,loop,done⟩ := out.trace
    rw [ite_eq_left last] at done
    simp only [leftover,ite_eq_left go]
    refine ⟨u,_,fun _ => ⟨loop.head.stock,loop.head.usable,_,loop.head.waiting⟩,?_,done.clean⟩
    intro q release
    rcases release with rfl|⟨away,_⟩
    · exact loop.head.away
    exact away
  rw [following,ite_eq_right go] at last
  change bytesLeft b = 0 at last
  rw [ite_eq_right go,ite_eq_left last] at out
  obtain ⟨_,mapping,installed⟩ := first.trace
  obtain ⟨_,ready,done⟩ := installed.trace
  simp only [leftover,ite_eq_right go]
  exact ⟨v,_,fun p => ready.carry p done,mapping.away ready,out⟩

theorem Result.carry (h : Result img b s z r a x word parent) (p : Plan b)
    (last : (following b).bytes = 0) : Carry img b z.mem a word (leftover b r a) := by
  obtain ⟨_,_,resources,away,drop⟩ := h.prepared last
  exact drop.carry p (resources p) away

theorem Result.linked (h : Result img b s z r a x word parent)
    (small : Cursor.wide b.limit = false) : Linked b r a parent := by
  obtain ⟨_,first,_⟩ := h.trace
  obtain ⟨_,mapping,_⟩ := first.trace
  exact mapping.linked small

theorem Carry.pageAt (carry : Carry img b m a word (leftover b r a))
    (layout : Linked b r a parent) :
    IdleChild b m (kernelPage b r a) ∧ kernelPage b r a ∉ (leftover b r a).pending := by
  obtain ⟨_,_,q,index,_,away,idle⟩ := carry.waiting
  rw [layout.slot.unique index]
  exact ⟨idle,away⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
