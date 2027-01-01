import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Step
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Complete

/-! Recover the loop invariant from the first batch. All three tests
are computed from the boot configuration. -/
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

def eligible (b : BootConfig) : Bool := decide
  ((width b).tag = 1 ∧ (livePage b).tag = 2 ∧ (descriptorEnd b).toNat ≤ 0xffffe00040000000)

def fuel (b : BootConfig) := 5 - consumed b

structure Eligible (b : BootConfig) : Prop where
  leaf : width b = .base
  guard : livePage b = .large .second
  top : (descriptorEnd b).toNat ≤ 0xffffe00040000000

namespace Eligible

theorem ofBool (h : eligible b = true) : Eligible b := by
  obtain ⟨lo,hi,limit⟩ := of_decide_eq_true h
  exact ⟨Page.tag_injective lo,Page.tag_injective hi,limit⟩

theorem ne (e : Eligible b) : (width b).tag ≠ (livePage b).tag := by
  rw [e.leaf,e.guard]
  decide +kernel

theorem short (e : Eligible b) : double b = false := by
  unfold double
  rw [e.leaf,e.guard]
  decide +kernel

theorem valid (e : Eligible b) (p : Plan b) (small : Cursor.wide b.limit = false)
    (region : Backed b) : Chunk.Valid b (Chunk.first b) := by
  have span := initialSpan p small region
  rw [e.leaf] at span
  exact ⟨span,initialBound p small region,(startBounds p small).1,rfl,e.top,e.guard⟩

theorem dest (e : Eligible b) :
    destination b r a parent = Attach.fresh (inventory b r a) := by
  simp only [destination,ite_eq_right e.ne,e.short,Bool.false_eq_true,ite_false]

theorem stock (e : Eligible b) :
    balance b r a = Attach.spent (inventory b r a) := by
  simp only [balance,ite_eq_right e.ne,e.short,Bool.false_eq_true,ite_false]

theorem index (e : Eligible b) : vpn b = (Chunk.first b).index := by
  unfold vpn
  rw [e.guard]
  rfl

theorem amount (e : Eligible b) : mappedLeaves b = (Chunk.first b).count := by
  unfold mappedLeaves
  rw [e.leaf]
  rfl

theorem bytes (e : Eligible b) : bytesLeft b = (Chunk.first b).advance.bytes := by
  rw [bytesLeft,e.amount,e.leaf]
  rfl

theorem firstTable (e : Eligible b) : data b word = (Chunk.first b).table word := by
  rw [data,firstIndex,e.amount,e.leaf]
  rfl

theorem capacity (e : Eligible b) (r : FreeRAM) (a : PAddr) :
    (inventory b r a).pending.length = fuel b + 1 := by
  have guard := e.guard
  have bits : lower b = true ∧ Allocate.deeper b = false := by
    unfold livePage at guard
    cases lo : lower b <;> cases hi : Allocate.deeper b <;>
      simp only [lo,hi,Bool.false_eq_true,↓reduceIte] at guard <;>
      cases guard
    exact ⟨rfl,rfl⟩
  have remain := Linear.Fill.remaining b r a
  simp only [inventory,bits.1,ite_true,Allocate.inventory,bits.2,Bool.false_eq_true,ite_false,
    Cached.spend_pending,List.length_drop,fuel]
  have bound : consumed b ≤ 2 := by
    unfold consumed
    split
    · decide
    split <;> decide
  omega

theorem filling (e : Eligible b) (h : Destination img b t u r a word parent) :
    Filling img b u a (node b r a parent) (Attach.fresh (inventory b r a)) word
      (Attach.spent (inventory b r a)) 1 := by
  rw [← e.stock,← e.dest (parent := parent)]
  refine ⟨h.anchor,h.range,h.parentCount e.ne e.short,⟨?_,h.input.region⟩,h.stock,h.usable,
    h.parentAway,h.away,h.waiting⟩
  have locked := h.held
  rw [e.leaf] at locked
  exact locked

theorem result (e : Eligible b) (h : Filled b u v r a word parent) :
    Filed b (Chunk.first b) u v (Attach.fresh (inventory b r a)) word := by
  unfold Filled batch at h
  rw [e.amount,e.guard,e.leaf,e.dest] at h
  exact h

end Eligible


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
