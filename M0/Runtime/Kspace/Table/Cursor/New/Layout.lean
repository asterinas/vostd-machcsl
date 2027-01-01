import M0.Runtime.Kspace.Table.Cursor.New.Spec

/-! Index both the thirteen callee saves and the seven scratch words
by the dynamically chosen frame. Only fixed offsets are evaluated. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

def positions : Saves := [(13,56),(12,48),(10,8),(12,40),(15,24),(14,16),(11,32)]

def head (d : Nat) (loc : PAddr) : Stores :=
  [(sp d + 56,loc),(sp d + 48,Stack.addr d + 327)]

def tail (d : Nat) (hi : PAddr) : Stores :=
  [(sp d + 8,Stack.addr d + 208),(sp d + 40,indexMask),
    (sp d + 24,descriptorBias),(sp d + 16,hi),(sp d + 32,Pool.Finish.Drop.bias)]

def scratch (d : Nat) (source hi : PAddr) := head d source ++ tail d hi

structure Layout (d : Nat) : Prop where
  room : Cursor.Room d
  depth : 240 ≤ d

namespace Layout
variable (layout : Layout d)
include layout

theorem saved :
    Slots.Area (d-240) 136 104 (Callee.Frame.slots sizeBytes) := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem frame : Callee.Frame.Layout sizeBytes (sp d) :=
  ⟨layout.saved.ready,layout.saved.bounds,layout.saved.apart⟩

theorem localArea : Slots.Area (d-240) 8 56 positions := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem base : (fromPA d).toNat + 240 = initStackPA.toNat + d := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  have p : (fromPA d).toNat = initStackPA.toNat + (d-240) :=
    (Slots.slot (d-240) (by omega) (by omega)).2
  omega

theorem top : (Callee.Frame.first sizeBytes (sp d)).toNat + 104 =
    initStackPA.toNat + d := by
  have start : (Callee.Frame.first sizeBytes (sp d)).toNat = initStackPA.toNat +
      (d-240+136) := layout.saved.start
  have := layout.depth
  omega

theorem arguments (source hi : PAddr) (space : Walk.StackSpace m) :
    FrameArgs (install m (scratch d source hi)) d source hi := by
  have slots : CanStore m (scratch d source hi) := StackStores.ready _ space layout.localArea.ready
  have sep : ((scratch d source hi).map Prod.fst).Pairwise Borrow.disjoint := layout.localArea.apart
  exact ⟨StackStores.read slots sep 2 _ _,StackStores.read slots sep 5 _ _,
    StackStores.read slots sep 4 _ _,StackStores.read slots sep 6 _ _,
    StackStores.read slots sep 3 _ _,StackStores.read slots sep 1 _ _,
    StackStores.read slots sep 0 _ _⟩

theorem locals (limit : PAddr) (space : Walk.StackSpace m) :
    Locals (install m (scratch d Cursor.location (direct limit))) limit d :=
  layout.arguments Cursor.location (direct limit) space

theorem footprint (source hi : PAddr) (m : Memory) :
    Writes m (install m (scratch d source hi)) (physical (sp d + 8)) 56 :=
  StackStores.footprint _ _ _ _ layout.localArea.bounds

theorem preserve (source hi : PAddr) {r : RegMap} (old : Callee.Frame.Saved sizeBytes (sp d) r m) :
    Callee.Frame.Saved sizeBytes (sp d) r (install m (scratch d source hi)) := by
  have write := layout.footprint source hi m
  have start : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-240+8) :=
    layout.localArea.start
  have stop := layout.top
  have := layout.depth
  intro c hit
  have ok := old c hit
  have bound := of_decide_eq_true (List.all_eq_true.mp layout.frame.bounds _
    (List.mem_map_of_mem hit))
  exact ⟨ok.1,write.keep ok.2 (.inl (Nat.le_trans (by omega) bound.1))⟩

theorem edits (s : State) (source hi : PAddr) : Writes s.mem
    (install (Callee.Frame.pushed sizeBytes (sp d) s).mem (scratch d source hi)) (fromPA d) 240 := by
  have start : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-240+8) :=
    layout.localArea.start
  have stop := layout.top
  have := layout.depth
  have := layout.base
  exact ((Callee.Frame.footprint s layout.frame).widen (by omega) (by omega)).trans
    ((layout.footprint source hi _).widen (by omega) (by omega))

end Layout

theorem Ready.layout (h : Ready s root limit d) : Layout d := ⟨h.room,h.depth⟩

end M0.Runtime.Kspace.Table.Cursor.New
