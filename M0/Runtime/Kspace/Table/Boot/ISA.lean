import M0.Runtime.Kspace.Table.Boot.FirstMapping

/-! Frame global words from the release of the constructor's root
through the first successful direct-map insertion. In particular
the hardware A/D policy survives both calls and the cursor advance. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open DirectMap.PTE.Encode (ISA)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a w : PAddr} {x : BitVec 32} {m n : Memory}

/-- Only the preemption counter changes between the end of the stack
and the AP page pool on the nonrecursive cursor path. -/
def PreservesData (m n : Memory) : Prop :=
  ∀ {q : PAddr} {k : Nat} {val : BitVec (8*k)}, Word m q k val →
    initStackPA.toNat + initStackSize ≤ q.toNat →
    q.toNat + k ≤ Input.Tail.apPA.toNat →
    apart preemptPA 4 q k → Word n q k val

theorem PreservesData.isa {harts : Nat} (h : PreservesData m n) (cell : ISA m w harts) : ISA n w harts :=
  cell.move fun c old => h old c.above c.bounds.2 c.counter

theorem Edits.data (e : Edits b a m n) (p : Plan b) (locked : Slot.Frame b a) :
    PreservesData m n := by
  intro q k val prev lo hi sep
  exact e.keep prev (.inl lo) sep (.inr (Nat.le_trans hi (Unlock.flag_high locked p)))

theorem Inspected.isa (h : Inspected img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    ∃ mask, ISA t.mem mask b.harts := by
  obtain ⟨u,⟨_,_,_,closed,_⟩,edits⟩ := h.edits small
  obtain ⟨mask,cell⟩ := closed.ready.cell
  exact ⟨mask,PreservesData.isa (edits.data p (h.firstFrame p cov small)) cell⟩

theorem FirstMapping.keep (h : FirstMapping img b s t r a x w) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    {q : PAddr} {k : Nat} {val : BitVec (8*k)} (prev : Word s.mem q k val)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat)
    (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) : Word t.mem q k val := by
  obtain ⟨seen,_,_,_,installed,finished⟩ := h.install small
  exact finished.keep installed p (seen.firstFrame p cov small) prev lo hi

theorem FirstMapping.isa (h : FirstMapping img b s t r a x w) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (cell : ISA s.mem w b.harts) : ISA t.mem w b.harts :=
  cell.move fun c old => h.keep p cov small old c.above c.bounds.2

end M0.Runtime.Kspace.Table.Boot
