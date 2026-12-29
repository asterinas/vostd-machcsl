import M0.Runtime.Metadata.Scan.Spec
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Steps

/-! The iterator mutates only its scratch area. The two occupied
ranges and the descriptor range lie below it in the same frame. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 950000

variable {s t u : State} {m : Model} {mem nextMem : Memory}

theorem Progress.trans (h : Progress s t) (k : Progress t u) : Progress s u :=
  ⟨h.edit.trans k.edit,k.gp.trans h.gp,k.frame.trans h.frame,k.info.trans h.info⟩

theorem Edit.read {a x : PAddr} (w : Edit mem nextMem) (old : Read imageBank mem a 8 x)
    (sep : apart scratch 112 (physical a) 8 := by decide +kernel) :
    Read imageBank nextMem a 8 x :=
  ⟨old.1,w.keep old.2 sep⟩

theorem Inputs.keep (h : Inputs m mem) (w : Edit mem nextMem) : Inputs m nextMem :=
  ⟨h.ordered,⟨w.read h.bounds.first,w.read h.bounds.last⟩,
   ⟨w.read h.pools.first,w.read h.pools.cursor,w.read h.pools.second,w.read h.pools.last⟩,
   ⟨w.keep h.published.beginAt (by decide +kernel),w.keep h.published.endAt (by decide +kernel)⟩,
   fun hit => w.has (h.space hit)⟩

theorem Inputs.start (h : Inputs m mem) (k : Pool) :
    Read imageBank mem k.index 8 (m.used k).lo := by
  cases k
  · exact h.pools.first
  exact h.pools.second

theorem Inputs.stop (h : Inputs m mem) (k : Pool) :
    Read imageBank mem (k.index+8) 8 (m.used k).hi := by
  cases k
  · exact h.pools.cursor
  exact h.pools.last

def locals (m : Model) (k : Pool) : Stores :=
  [(metaSP+112,(m.left k).lo),(metaSP+120,(m.left k).hi),
   (metaSP+128,(m.right k).lo),(metaSP+136,(m.right k).hi)]

end M0.Runtime.Metadata.Scan
