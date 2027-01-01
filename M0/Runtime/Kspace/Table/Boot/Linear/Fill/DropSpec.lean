import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Spec
import M0.Runtime.Kspace.Table.DirectMap.Drop.Link

/-! The destructor reads the original lock level at offset 105.
After a descent the live level at offset 104 differs. Lower tags
can hold any word because the loop clears them without loading them. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}
abbrev d := cursorDepth

structure Upper (m : Memory) (root limit : PAddr) : Prop where
  small : Cursor.wide limit = false
  active : Read imageBank m (tag d 2) 8 1
  descriptor : Read imageBank m (tag d 2 + 8) 8 (Slot.va root 0)
  fourth : Read imageBank m (tag d 3) 8 0
  beginAt : Read imageBank m (base d + 88) 8 (direct 0)
  stop : Read imageBank m (base d + 96) 8 (direct limit)
  current : Read imageBank m (base d + 105) 1 (Cursor.Lock.byteLevel limit)

structure View (m : Memory) (root limit : PAddr) : Prop extends Upper m root limit where
  lower : ∀ i < 2, ∃ v, Read imageBank m (tag d i) 8 v

structure Ready (s : State) (root limit : PAddr) : Prop extends IteratorFrame s where
  view : View s.mem root limit

theorem Upper.selected (h : Upper m root limit) : Cursor.New.Pack.selected limit = 2 := by
  rw [Cursor.New.Pack.selected,h.small]
  rfl

theorem Upper.copy (h : Upper m root limit)
    (keep : ∀ {q k val}, Word m q k val →
      (physical (tag d 2)).toNat ≤ q.toNat →
      TailGuards.OutsideVA q k ∧ apart (physical (base d + 104)) 1 q k →
      Word n q k val) : Upper n root limit :=
  ⟨h.small,⟨h.active.1,keep h.active.2 (by decide +kernel) (by decide +kernel)⟩,
    ⟨h.descriptor.1,keep h.descriptor.2 (by decide +kernel) (by decide +kernel)⟩,
    ⟨h.fourth.1,keep h.fourth.2 (by decide +kernel) (by decide +kernel)⟩,
    ⟨h.beginAt.1,keep h.beginAt.2 (by decide +kernel) (by decide +kernel)⟩,
    ⟨h.stop.1,keep h.stop.2 (by decide +kernel) (by decide +kernel)⟩,
    ⟨h.current.1,keep h.current.2 (by decide +kernel) (by decide +kernel)⟩⟩

structure Post (s t : State) (root limit : PAddr) : Prop
    extends Drop.Args t d root limit Drop.returnPC where
  keeps : ∀ k : BitVec 5, k ∉ [1,2,6,10,11,12,13,14,15] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem initStackPA initStackSize
  rootSlot : ∀ {a}, RootSlot s.mem a → RootSlot t.mem a

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
