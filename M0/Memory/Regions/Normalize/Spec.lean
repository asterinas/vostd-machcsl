import M0.Code.Advance
import M0.Memory.Regions.Geometry
import M0.Memory.Regions.Collect.Result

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
def afterFill := rv_next% base [119]
def afterCopy := rv_next% base [128]
def afterMerge := rv_next% base [305]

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

def ramFor (b : BootConfig) : Region := ⟨b.base, b.bytes, 8⟩
def ram := ramFor bootConfig
def kernelBytes := KA.bssEnd - KA.kernelBase
def pageUp (n : Addr) : Addr := (n + 0xfff) &&& 0xfffffffffffff000
def kernel (size : Addr) : Region := ⟨KA.linked.physBase, size, 4⟩
def blobFor (b : BootConfig) (size : Addr) : Region := ⟨b.dtb, size, 5⟩
def blob := blobFor bootConfig

def seedFor (b : BootConfig) (xs : Bytes) (k size : Addr) :=
  (blobFor b size).put ((kernel k).put ((ramFor b).put xs 0) 24) 48

def seed := seedFor bootConfig

def records (xs : Bytes) (k size : Addr) (b : BootConfig := bootConfig) :=
  (ramFor b).atOffset xs 0 ∧ (kernel k).atOffset xs 24 ∧ (blobFor b size).atOffset xs 48

theorem seedFor_eq (b : BootConfig) (xs : Bytes) (k size : Addr) (h : records xs k size b) :
    seedFor b xs k size = xs := by
  rw [seedFor, Region.put_eq _ _ _ h.1, Region.put_eq _ _ _ h.2.1, Region.put_eq _ _ _ h.2.2]

theorem seed_eq (xs : Bytes) (k size : Addr) (h : records xs k size) :
    seed xs k size = xs := seedFor_eq _ _ _ _ h

def liveFor (b : BootConfig) : List (Reg × Addr) :=
  [(2, sp), (8, Collect.output), (9, destination), (18, b.limit), (19, 0x3000),
   (20, 0x48), (21, 0), (22, tmp)]

def live := liveFor bootConfig

end M0.Regions.Normalize
