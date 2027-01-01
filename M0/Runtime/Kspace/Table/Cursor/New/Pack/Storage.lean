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

variable {b : BootConfig} {s t u : State} {a source hi : PAddr} {g : Guard} {d : Nat} {m m' : Memory}

def locations : Saves := [(0,64),(0,80),(0,96),(0,112)]
def vacant (d : Nat) : Stores :=
  [(sp d+64,0),(sp d+80,0),(sp d+96,0),(sp d+112,0)]

def offset (g : Guard) := 64 + 16 * g.index
def guardVA (d : Nat) (g : Guard) := sp d + BitVec.ofNat 64 (offset g)
def cell (d : Nat) (g : Guard) := sp d + BitVec.ofNat 64 (offset g+8)
def pair (d : Nat) (a : PAddr) (g : Guard) : Stores :=
  [(guardVA d g,1),(cell d g,Slot.va a 0)]

def pairOffsets (g : Guard) : Saves :=
  [(11,BitVec.ofNat 12 (offset g)),(22,BitVec.ofNat 12 (offset g+8))]

def filled (m : Memory) (d : Nat) (a : PAddr) (g : Guard) :=
  install (install m (vacant d)) (pair d a g)

theorem adjacent : guardVA d g + 8 = cell d g := by
  rw [guardVA,cell,BitVec.add_assoc,BitVec.ofNat_add]; rfl

variable (layout : Layout d)
include layout

theorem array : Slots.Area (d-240) 64 64 locations := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem area (g : Guard) : Slots.Area (d-240) (offset g) 16 (pairOffsets g) := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  rcases g.cases with rfl|rfl|rfl|rfl <;>
    exact Slots.area _ _ _ _ (by omega) (by simp [offset,Guard.atIndex]; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem cells (space : Walk.StackSpace m) : CanStore m (vacant d) :=
  StackStores.ready _ space (array layout).ready

theorem clearEdit (m : Memory) :
    Writes m (install m (vacant d)) (physical (sp d + 64)) 64 :=
  StackStores.footprint _ _ _ _ (array layout).bounds

def atTag (d i : Nat) := sp d + BitVec.ofNat 64 (64 + 16 * i)

theorem zeroTag (space : Walk.StackSpace m) (i : Nat) (hi : i < 4) :
    Read imageBank (install m (vacant d)) (atTag d i) 8 0 := by
  have sep : ((vacant d).map Prod.fst).Pairwise Borrow.disjoint := (array layout).apart
  refine StackStores.read (cells layout space) sep i _ _ ?_
  have bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases bound with rfl|rfl|rfl|rfl <;> rfl

theorem pairReady (space : Walk.StackSpace m) (a : PAddr) (g : Guard) :
    CanStore m (pair d a g) := by
  refine StackStores.ready _ space ?_
  have ok := (area layout g).ready
  rcases g.cases with rfl|rfl|rfl|rfl <;> exact ok

theorem pairApart (a : PAddr) (g : Guard) : ((pair d a g).map Prod.fst).Pairwise Borrow.disjoint := by
  have ok := (area layout g).apart
  rcases g.cases with rfl|rfl|rfl|rfl <;> exact ok

theorem pairEdit (m : Memory) (a : PAddr) (g : Guard) :
    Writes m (install m (pair d a g)) (physical (guardVA d g)) 16 := by
  refine StackStores.footprint _ _ _ _ ?_
  have ok := (area layout g).bounds
  rcases g.cases with rfl|rfl|rfl|rfl <;> exact ok

theorem edits (m : Memory) (a : PAddr) (g : Guard) :
    Writes m (filled m d a g) (physical (sp d + 64)) 64 := by
  have addr : (physical (guardVA d g)).toNat =
      initStackPA.toNat + (d-240 + offset g) := (area layout g).start
  have base : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-240+64) :=
    (array layout).start
  have bound : 64 ≤ offset g ∧ offset g ≤ 112 := by unfold offset; have := g.bound; omega
  exact (clearEdit layout m).trans ((pairEdit layout _ a g).widen (by omega) (by omega))

end M0.Runtime.Kspace.Table.Cursor.New.Pack
