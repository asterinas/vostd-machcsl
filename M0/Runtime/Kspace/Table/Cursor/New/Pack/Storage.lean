import M0.Runtime.Kspace.Table.Cursor.New.Pack.Spec

/-! The temporary guard array occupies offsets [64,128). Only the
initialized discriminants and one descriptor are observed by name. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 450000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

def locations : Saves := [(0,64),(0,80),(0,96),(0,112)]
def vacant (d : Nat) : Stores :=
  [(sp d+64,0),(sp d+80,0),(sp d+96,0),(sp d+112,0)]

def offset (limit : PAddr) := if wide limit then 112 else 96
def guardVA (d : Nat) (limit : PAddr) := sp d + BitVec.ofNat 64 (offset limit)
def cell (d : Nat) (limit : PAddr) := sp d + BitVec.ofNat 64 (offset limit+8)
def pair (d : Nat) (a limit : PAddr) : Stores :=
  [(guardVA d limit,1),(cell d limit,Slot.va a 0)]

def pairOffsets (limit : PAddr) : Saves :=
  if wide limit then [(11,112),(22,120)] else [(11,96),(22,104)]

def filled (m : Memory) (d : Nat) (a limit : PAddr) :=
  install (install m (vacant d)) (pair d a limit)

theorem adjacent : guardVA d limit + 8 = cell d limit := by
  rw [guardVA,cell,BitVec.add_assoc,BitVec.ofNat_add]; rfl

variable (layout : Layout d)
include layout

theorem array : Slots.Area (d-240) 64 64 locations := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem area (limit : PAddr) : Slots.Area (d-240) (offset limit) 16 (pairOffsets limit) := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  unfold offset pairOffsets
  split <;> exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem cells (space : Walk.StackSpace m) : CanStore m (vacant d) :=
  StackStores.ready _ space (array layout).ready

theorem clearEdit (m : Memory) :
    Writes m (install m (vacant d)) (physical (sp d + 64)) 64 :=
  StackStores.footprint _ _ _ _ (array layout).bounds

theorem first (space : Walk.StackSpace m) (limit : PAddr) :
    Read imageBank (install m (vacant d)) (guardVA d limit) 8 0 := by
  have sep : ((vacant d).map Prod.fst).Pairwise Borrow.disjoint := (array layout).apart
  unfold guardVA offset
  split
  · exact StackStores.read (cells layout space) sep 3 _ _
  exact StackStores.read (cells layout space) sep 2 _ _

theorem pairReady (space : Walk.StackSpace m) (a limit : PAddr) :
    CanStore m (pair d a limit) := by
  refine StackStores.ready _ space ?_
  have ok := (area layout limit).ready
  cases h : wide limit <;>
    simp only [pair,guardVA,cell,offset,pairOffsets,h,ite_true,ite_false,Bool.false_eq_true] at ok ⊢ <;>
    exact ok

theorem pairApart (a limit : PAddr) : ((pair d a limit).map Prod.fst).Pairwise Borrow.disjoint := by
  have ok := (area layout limit).apart
  cases h : wide limit <;>
    simp only [pair,guardVA,cell,offset,pairOffsets,h,ite_true,ite_false,Bool.false_eq_true] at ok ⊢ <;>
    exact ok

theorem pairEdit (m : Memory) (a limit : PAddr) :
    Writes m (install m (pair d a limit)) (physical (guardVA d limit)) 16 := by
  refine StackStores.footprint _ _ _ _ ?_
  have ok := (area layout limit).bounds
  cases h : wide limit <;>
    simp only [pair,guardVA,cell,offset,pairOffsets,h,ite_true,ite_false,Bool.false_eq_true] at ok ⊢ <;>
    exact ok

theorem edits (m : Memory) (a limit : PAddr) :
    Writes m (filled m d a limit) (physical (sp d + 64)) 64 := by
  have addr : (physical (guardVA d limit)).toNat =
      initStackPA.toNat + (d-240 + offset limit) := (area layout limit).start
  have base : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-240+64) :=
    (array layout).start
  have bound : 96 ≤ offset limit ∧ offset limit ≤ 112 := by unfold offset; split <;> decide
  exact (clearEdit layout m).trans ((pairEdit layout _ a limit).widen (by omega) (by omega))

end M0.Runtime.Kspace.Table.Cursor.New.Pack
