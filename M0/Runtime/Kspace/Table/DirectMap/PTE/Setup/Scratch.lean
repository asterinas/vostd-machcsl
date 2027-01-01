import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Frame

/-! Store the physical page and unpacked mapping attributes below
the saved registers. The level byte checked later occupies the slot
immediately preceding the physical page. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory}

def localPA (d i : Nat) := physical (sp d + BitVec.ofNat 64 i)
def page (m : Memory) (d : Nat) (pa : PAddr) := put (localPA d 8) 8 pa m
def levelByte (m : Memory) (d : Nat) (l : Page) (pa : PAddr) :=
  put (localPA d 16) 1 l.level (page m d pa)
def low (m : Memory) (d : Nat) (l : Page) (pa : PAddr) := put (localPA d 17) 1 4 (levelByte m d l pa)
def highByte (m : Memory) (d : Nat) (l : Page) (pa : PAddr) (exec : Bool := false) := put (localPA d 18) 1 (PageEntry.perms exec) (low m d l pa)
def scratch (m : Memory) (d : Nat) (l : Page) (pa : PAddr) (exec : Bool := false) := put (localPA d 19) 1 2 (highByte m d l pa exec)
def localBytes (m : Memory) (d : Nat) (l : Page) (pa : PAddr) (exec : Bool := false) :=
  put (localPA d 7) 1 (l.level) (scratch m d l pa exec)

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

namespace Layout
variable (r : Layout d)
include r

theorem byteOffset (i : Nat) (small : i ≤ 19 := by decide) :
    (localPA d i).toNat = (physical (sp d)).toNat + i := by
  have := r.localRoom.upper
  have base := (byte (depth d + i) (by omega)).2.2
  rw [← Stack.plus] at base
  exact base.trans (by rw [r.base,Nat.add_assoc])

theorem init (m : Memory) (l : Page) (pa : PAddr) (exec : Bool := false) :
    Writes m (scratch m d l pa exec) (localPA d 7) 13 := by
  have head := r.byteOffset 7
  have pageAt := r.byteOffset 8
  have sizeAt := r.byteOffset 16
  have lowAt := r.byteOffset 17
  have highAt := r.byteOffset 18
  have kindAt := r.byteOffset 19
  have w := Writes.store m (localPA d 8) 8 pa
  have tag := Writes.store (page m d pa) (localPA d 16) 1 l.level
  have a := Writes.store (levelByte m d l pa) (localPA d 17) 1 4
  have b := Writes.store (low m d l pa) (localPA d 18) 1 (PageEntry.perms exec)
  have c := Writes.store (highByte m d l pa exec) (localPA d 19) 1 2
  exact ((((w.widen (by omega) (by omega)).trans (tag.widen (by omega) (by omega))).trans
    (a.widen (by omega) (by omega))).trans (b.widen (by omega) (by omega))).trans
    (c.widen (by omega) (by omega))

theorem scratchWrites (m : Memory) (l : Page) (pa : PAddr) (exec : Bool := false) :
    Writes m (localBytes m d l pa exec) (localPA d 7) 13 :=
  (r.init m l pa exec).trans ((Writes.store (scratch m d l pa exec) (localPA d 7) 1
    (l.level)).widen (by omega) (by omega))

theorem inside {m' : Memory} (edit : Writes m m' (localPA d 7) 13) :
    Writes m m' (physical (sp d)) 48 := by
  have := r.byteOffset 7
  exact edit.widen (by omega) (by omega)

theorem preserve {m' : Memory} {regs : RegMap} (prev : Saved d regs m)
    (edit : Writes m m' (localPA d 7) 13) : Saved d regs m' := by
  have pos := r.byteOffset 7
  have base := r.base
  have start : (physical (sp d + 24)).toNat = initStackPA.toNat + (depth d+24) := r.saves.start
  intro c hit
  have old := prev c hit
  have low : (physical (sp d + 24)).toNat ≤ (physical (sp d + c.2.signExtend 64)).toNat :=
    (of_decide_eq_true (List.all_eq_true.mp r.saves.bounds _ (List.mem_map_of_mem hit))).1
  exact ⟨old.1,edit.keep old.2 (.inl (by omega))⟩

end Layout

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
