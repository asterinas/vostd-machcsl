import M0.Runtime.Kspace.Table.Cursor.Find.Spec
import M0.Runtime.Kspace.Table.Replenish.Cycle.Root

/-! Decode the root using the installed-pointer proof, including the
leaf check of the ELF. The slot can be any kernel-half index. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open Replenish.Cycle (RootPage Output)

variable {b : BootConfig} {r : FreeRAM} {out : Output}

theorem nonleaf (page : RootPage b root r out) (j : Fin 256) :
    Enter.selected out.page (256+j.val) &&& 14 = 0 := by
  have fits := page.fits j
  have flags : Enter.selected out.page (256+j.val) &&& 15 = 1 := by
    rw [page.entries,Loop.installed (page.lookup j)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,fits.encoded]
    change (page.child j).toNat / 4 + 1 &&& (2^4-1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have := fits.aligned
    omega
  rw [← show (15 : PAddr) &&& 14 = 14 from rfl,← BitVec.and_assoc,flags]
  rfl

theorem Lookup.atSlot (page : RootPage b root r out) (mapped : Memset.Region bank root 4096)
    (j : Fin 256) : Lookup bank root (page.child j) out.page (256+j.val) :=
  ⟨mapped,(page.valid (by omega : 256+j.val < 512)).mpr (by omega),
    Find.nonleaf page j,page.decode j⟩

theorem Lookup.ofPage (page : RootPage b root r out) (mapped : Memset.Region bank root 4096) :
    Lookup bank root (page.child 0) out.page 256 :=
  Lookup.atSlot page mapped 0

end M0.Runtime.Kspace.Table.Cursor.Find
