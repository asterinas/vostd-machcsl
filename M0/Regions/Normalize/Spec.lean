import M0.Regions.Collect.Result

/-! The record format used on both sides of into_non_overlapping.
Each tag is a single byte. No conditions are placed on the seven padding
bytes following the tag, or on elements beyond the recorded count. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def base := KA.normalizeRegions
def sp := frameSP - 0x6060
def tmp := sp + 0x10
def buf := sp + 0x3018
def bound := buf + 0x3000
def afterFill := base + 0x152
def afterCopy := base + 0x16a
def afterMerge := base + 0x396

structure Region where
  start : Addr
  size : Addr
  tag : BitVec 8

def Region.atOffset (x : Region) (xs : Bytes) (off : Nat) : Prop :=
  read xs off 8 = x.start ∧ read xs (off + 8) 8 = x.size ∧ xs (off + 16) = x.tag

def Region.check (x : Region) (xs : Bytes) (off : Nat) :=
  checkWord (read xs off 8) x.start && checkWord (read xs (off + 8) 8) x.size &&
    xs (off + 16) == x.tag

def Region.put (x : Region) (xs : Bytes) (off : Nat) : Bytes :=
  write (write (write xs off 8 x.start) (off + 8) 8 x.size) (off + 16) 1 x.tag

theorem Region.put_eq (x : Region) (xs : Bytes) (off : Nat) (h : x.atOffset xs off) :
    x.put xs off = xs := by
  rw [put, Dram.unchanged _ h.1, Dram.unchanged _ h.2.1, Collect.sameByte _ h.2.2]

theorem Region.check_eq (x : Region) (xs : Bytes) (off : Nat) :
    x.check xs off = true ↔ x.atOffset xs off := by
  simp only [check, atOffset, Bool.and_eq_true, checkWord_eq, beq_iff_eq, and_assoc]

def ram : Region := ⟨0x80000000, 0x08000000, 8⟩
def kernelBytes := KA.bssEnd - KA.kernelBase
def pageUp (n : Addr) : Addr := (n + 0xfff) &&& 0xfffffffffffff000
def kernel (size : Addr) : Region := ⟨KA.linked.physBase, size, 4⟩
def blob (size : Addr) : Region := ⟨dtb, size, 5⟩

def seed (xs : Bytes) (k size : Addr) :=
  (blob size).put ((kernel k).put (ram.put xs 0) 24) 48

def records (xs : Bytes) (k size : Addr) :=
  ram.atOffset xs 0 ∧ (kernel k).atOffset xs 24 ∧ (blob size).atOffset xs 48

theorem seed_eq (xs : Bytes) (k size : Addr) (h : records xs k size) :
    seed xs k size = xs := by
  rw [seed, Region.put_eq _ _ _ h.1, Region.put_eq _ _ _ h.2.1, Region.put_eq _ _ _ h.2.2]

def live : List (Reg × Addr) :=
  [(2, sp), (8, Collect.output), (9, destination), (18, 0x88000000), (19, 0x3000),
   (20, 0x48), (21, 0), (22, tmp)]

end M0.Regions.Normalize
