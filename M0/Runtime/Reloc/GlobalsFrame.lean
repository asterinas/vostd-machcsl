import M0.Runtime.Reloc.GlobalsSeed
import M0.DeviceTree.Reservations.PublishRun

/-! Untouched globals are outside every writable frame. The DTB,
read-only bytes, descriptor and Once flag belong to the parser view
itself and are recovered from the published spans. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open View Geometry Allocation M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Globals

variable {m t : Memory} {s : State} {b : BootConfig} {img : Image} {dt : File} {pa : PAddr}

def Safe (a : PAddr) (n : Nat) : Prop :=
  Parser.Stable a n ∧ Discover.Safe a n ∧ DecodeRoute.Stable a n ∧
    Reserve.outside a n ∧ CollectEnd.Stable a n ∧ Bridge.Stable a n

instance (a : PAddr) (n : Nat) : Decidable (Safe a n) := by unfold Safe; infer_instance

theorem Saved.move (h : Saved m)
    (keep : ∀ {a n x}, Report.Word m a n x → Safe a n → Report.Word t a n x) : Saved t := by
  obtain ⟨v,max⟩ := h.max
  refine ⟨keep h.lock ?_,keep h.level ?_,keep h.isa ?_,keep h.serial ?_,keep h.custom ?_,
    keep h.state ?_,⟨v,keep max ?_⟩,keep h.ptr ?_,keep h.length ?_,keep h.empty ?_,
    keep h.offset ?_,keep h.mode ?_,keep h.id ?_,keep h.cmd ?_⟩
  all_goals decide +kernel

/-- Every frame of the table normalizer and its callers lies below the
possible placement of the device tree. -/
theorem above (hi : Input.Tail.apPA.toNat ≤ pa.toNat) (n : Nat) : Bridge.Stable pa n := by
  have list (xs : List Interval) (bound : ∀ q ∈ xs, q.start+q.len ≤ Input.Tail.apPA.toNat) :
      ∀ q ∈ xs, q.apart ⟨pa.toNat,n⟩ :=
    fun q h => Or.inl (Nat.le_trans (bound q h) hi)
  have word (a : PAddr) (k : Nat) (bound : a.toNat+k ≤ Input.Tail.apPA.toNat) :
      apart a k pa n := Or.inl (Nat.le_trans bound hi)
  refine ⟨⟨list Alignment.footprint ?_,⟨word _ _ ?_,word _ _ ?_⟩,
    list Geometry.Normalize.footprint ?_,word _ _ ?_⟩,
    ⟨word _ _ ?_,word _ _ ?_⟩,list Release.footprint ?_,list Extension.footprint ?_⟩
  all_goals decide +kernel

theorem preserved (h : Discover.Published img pa dt m) (sep : View.separated m)
    (hi : Input.Tail.apPA.toNat ≤ pa.toNat) (keep : ∀ {a n v},
      Report.Word m a n v → Bridge.Stable a n → Report.Word t a n v) :
    Discover.Published img pa dt t := by
  refine ⟨Discover.asSpan (keep (Discover.asWord sep h.file) (above hi dt.size)),
    Discover.asSpan (keep (Discover.asWord sep h.ro) ?_),
    Discover.asSpan (keep (Discover.asWord sep h.desc) ?_),keep h.flag ?_⟩
  · change Bridge.Stable initRoPA initRoSize
    decide +kernel
  · change Bridge.Stable globalPA 56
    decide +kernel
  decide +kernel

theorem assemble {machine : MachineConfig} {fw : Nat} (i : Input machine dt pa fw)
    (sep : View.separated m) (pub : Discover.Published img pa dt m)
    (h : Saved m) (ok : imageOK img = true) : Globals i.config m := by
  have hit : (Span.mk initRoPA initRoSize (fun _ => 0)).covers Log.lookup 1 = true :=
    by decide +kernel
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  have sample := (View.field sep pub.ro hit).mpr ok.1.1.1.1.1
  refine ⟨h.lock,h.level,?_,?_,pub.flag,h.isa,h.serial,h.custom,sample,h.state,h.max,
    h.ptr,h.length,h.empty,h.offset,h.mode,h.id,h.cmd⟩
  · rw [i.address,View.field sep pub.desc
      (show (Span.mk globalPA 56 (fun _ => 0)).covers globalPA 8 = true by decide +kernel)]
    simp only [Span.read,Span.offset,Nat.sub_self]
    exact Find.base_eq pa dt
  rw [View.field sep pub.desc
    (show (Span.mk globalPA 56 (fun _ => 0)).covers (globalPA+8) 8 = true by decide +kernel)]
  simp only [Span.read,Span.offset,show (globalPA+8).toNat - globalPA.toNat = 8 by decide +kernel]
  have raw := Find.load64 pa dt 1
  change read (Find.raw pa dt) 8 8 = BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1) at raw
  rw [raw]
  change BitVec.setWidth 64 _ = BitVec.ofNat 64 dt.size
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,i.header.2]

end Globals

end M0.Runtime.Reloc
