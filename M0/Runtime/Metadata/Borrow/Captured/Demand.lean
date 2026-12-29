import M0.Runtime.Metadata.Borrow.Captured.Levels
import M0.Runtime.Metadata.Borrow.Captured.Capacity

/-! Number of table pages needed by a contiguous Sv48 descriptor mapping
starting in an empty root slot. The loop cursor counts descriptor pages,
which each cover 256 KiB of tracked RAM. -/
namespace M0.Runtime.Metadata.Borrow.Captured.Demand
open MachCSL Pools Allocation

def start (b : BootConfig) := b.ram.base / 0x40000
def total (b : BootConfig) := FrameMeta.pageCount b.ram

/-- Allocate the table below the root on the first visit. -/
abbrev root (i : Nat) : Prop := i = 0

/-- A fresh child below an L3 entry is needed at a 1 GiB boundary. -/
abbrev middle (b : BootConfig) (i : Nat) : Prop :=
  i = 0 ∨ (start b + i) % 262144 = 0

/-- A fresh child below an L2 entry is needed at a 2 MiB boundary. -/
abbrev last (b : BootConfig) (i : Nat) : Prop :=
  i = 0 ∨ (start b + i) % 512 = 0

/-- For a nonempty prefix there is one initial page at each of the
three levels, plus one per subsequent crossing of a table boundary. -/
def count (b : BootConfig) (n : Nat) : Nat :=
  if n = 0 then 0
  else 3 + ((start b + n - 1) / 262144 - start b / 262144) +
    ((start b + n - 1) / 512 - start b / 512)

def Room (c : Cursors) (k : Nat) := k * 4096 ≤ directBytes c

def rootLeft (b : BootConfig) (i : Nat) := count b (total b) - count b i
def lastLeft (b : BootConfig) (i : Nat) :=
  (if last b i then 1 else 0) + rootLeft b (i + 1)
def middleLeft (b : BootConfig) (i : Nat) :=
  (if middle b i then 1 else 0) + lastLeft b i

abbrev rootRoom (b : BootConfig) (i : Nat) (c : Cursors) := Room c (rootLeft b i)
abbrev middleRoom (b : BootConfig) (i : Nat) (c : Cursors) := Room c (middleLeft b i)
abbrev lastRoom (b : BootConfig) (i : Nat) (c : Cursors) := Room c (lastLeft b i)

variable {b : BootConfig} {i j n : Nat}

@[simp] theorem count_zero (b : BootConfig) : count b 0 = 0 := rfl

theorem count_succ (b : BootConfig) (i : Nat) :
    count b (i+1) = count b i + (if root i then 1 else 0) +
      (if middle b i then 1 else 0) + (if last b i then 1 else 0) := by
  cases i with
  | zero =>
    simp [count,root,middle,last]
  | succ i =>
    simp [count,root,middle,last]
    split <;> split <;> omega

theorem count_mono (b : BootConfig) (h : i ≤ j) : count b i ≤ count b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count_succ]; omega

theorem rootLeft_eq (hi : i < total b) :
    rootLeft b i = (if root i then 1 else 0) + middleLeft b i := by
  have grow := count_mono b (show i+1 ≤ total b from hi)
  rw [count_succ] at grow
  rw [rootLeft,middleLeft,lastLeft,rootLeft,count_succ]
  omega

theorem middle_last (h : middle b i) : last b i := by
  unfold middle at h
  unfold last
  omega

theorem initial (b : BootConfig) (c : Cursors) :
    rootRoom b 0 c ↔ count b (total b) * 4096 ≤ directBytes c := by
  simp [rootRoom,Room,rootLeft]

end M0.Runtime.Metadata.Borrow.Captured.Demand
