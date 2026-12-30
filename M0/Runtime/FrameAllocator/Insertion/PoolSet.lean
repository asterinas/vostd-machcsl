import M0.Runtime.FrameAllocator.Lists.Transport

/-! Address an arbitrary buddy table. Its four-word headers use
32-byte strides, followed by the table's aggregate byte count.
Only geometry and mapping constraints depend on its current location. -/
namespace M0.Runtime.FrameAllocator.Insertion
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

def bucketVA (base : PAddr) (i : Nat) := base + (BitVec.ofNat 64 i <<< 5)
def header (base : PAddr) (i : Nat) := physical (bucketVA base i)
def field (base : PAddr) (i : Nat) (off : PAddr) := physical (bucketVA base i + off)
def totalVA (base : PAddr) (capacity : Nat) := base + BitVec.ofNat 64 (32*capacity)
def totalPA (base : PAddr) (capacity : Nat) := physical (totalVA base capacity)
def bytes (capacity : Nat) := 32*capacity + 8

def offsets : List PAddr := [0,8,16,24]

structure Table (base : PAddr) (capacity : Nat) : Prop where
  capacityOK : capacity ≤ 32
  legalAt (i : Nat) (small : i < capacity) (off : PAddr) (ok : off ∈ offsets := by decide) :
    legal (bucketVA base i + off) 8 imageBank = true
  total : legal (totalVA base capacity) 8 imageBank = true
  headerAt (i : Nat) (small : i < capacity) :
    (header base i).toNat = (physical base).toNat + 32 * i
  position (i : Nat) (small : i < capacity) (off : PAddr) (ok : off ∈ offsets := by decide) :
    (field base i off).toNat = (header base i).toNat + off.toNat
  last : (totalPA base capacity).toNat = (physical base).toNat + 32*capacity
  above : initRoPA.toNat ≤ (physical base).toNat
  below : (physical base).toNat + bytes capacity ≤ Input.Tail.apPA.toNat
  counter : apart ListId.counter 8 (physical base) (bytes capacity)

structure Bucket (b : BootConfig) (m : Memory) (base : PAddr) (i : Nat) (id : PAddr)
    (xs : List PAddr) : Prop where
  head : Word m (field base i 0) 8 (Lists.front xs)
  tail : Word m (field base i 8) 8 (Lists.back xs)
  length : Word m (field base i 16) 8 (BitVec.ofNat 64 xs.length)
  label : Word m (field base i 24) 8 id
  nodup : xs.Nodup
  chain : Lists.Chain b m i id 0 xs

variable {b : BootConfig} {m n : Memory} {base id : PAddr} {i capacity : Nat} {xs : List PAddr}

theorem Bucket.global_iff :
    Bucket b m Buddy.set i id xs ↔ Lists.Bucket b m i id xs :=
  ⟨fun h => ⟨h.head,h.tail,h.length,h.label,h.nodup,h.chain⟩,
    fun h => ⟨h.head,h.tail,h.length,h.label,h.nodup,h.chain⟩⟩

theorem Bucket.transport (h : Bucket b m base i id xs)
    (header : ∀ {off x}, Word m (field base i off) 8 x → off ∈ offsets →
      Word n (field base i off) 8 x)
    (keep : ∀ {a}, a ∈ xs → Slot.Frame b a → Lists.Copy b m n a) :
    Bucket b n base i id xs :=
  ⟨header h.head (by decide),header h.tail (by decide),header h.length (by decide),
    header h.label (by decide),h.nodup,h.chain.transport keep⟩

namespace Table
variable (l : Table base capacity) (hi : i < capacity)
include l hi

theorem slot (off : PAddr) (ok : off ∈ offsets := by decide) :
    (header base i).toNat ≤ (field base i off).toNat ∧
    (field base i off).toNat + 8 ≤ (header base i).toNat + 32 := by
  have small : off.toNat ≤ 24 := by
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl <;> decide
  rw [l.position i hi off ok]
  omega

theorem bounds (off : PAddr) (ok : off ∈ offsets := by decide) :
    (physical base).toNat ≤ (field base i off).toNat ∧
    (field base i off).toNat + 8 ≤ (totalPA base capacity).toNat := by
  have slot := l.slot hi off ok
  rw [l.headerAt i hi] at slot
  rw [l.last]
  omega

theorem counterField (off : PAddr) (ok : off ∈ offsets := by decide) :
    apart (field base i off) 8 ListId.counter 8 := by
  have bound := l.bounds hi off ok
  rw [l.last] at bound
  have sep := l.counter
  unfold apart bytes at sep
  unfold apart
  omega

theorem different {j : Nat} (small : j < capacity) (neq : i ≠ j) (off : PAddr)
    (ok : off ∈ offsets := by decide) : apart (header base i) 32 (field base j off) 8 := by
  have slot := l.slot small off ok
  rw [l.headerAt j small] at slot
  rw [apart,l.headerAt i hi]
  omega

theorem pair (x y : PAddr) (left : x ∈ offsets := by decide)
    (right : y ∈ offsets := by decide) (sep : apart x 8 y 8 := by decide) :
    apart (field base i x) 8 (field base i y) 8 := by
  rw [apart,l.position i hi x left,l.position i hi y right]
  unfold apart at sep
  omega

end Table
end M0.Runtime.FrameAllocator.Insertion
