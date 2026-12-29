import M0.Runtime.FrameAllocator.PushChunk.Prepare
import M0.Runtime.FrameAllocator.Probe.Link

/-! The probe writes only its stack output, the ID counter and the
identity field of the selected empty list. Recover every saved slot,
descriptor field and list word required by the push. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {s u v : State} {lo id total : PAddr} {k : Nat} {assigned : Bool}

theorem probed {m n t : Memory} (lay : PushFront.Layout b lo k)
    (inc : Writes m n ListId.counter 8) (change : Writes n t (Probe.field k) 8) :
    PushFront.Effect b lo k m t :=
  ⟨inc.toShape.trans change.toShape,fun old counter list _ _ =>
    (change.widen (lay.fieldBound 24).1 (lay.fieldBound 24).2).keep
      (inc.keep old counter) list⟩

theorem vacant (p : Plan b) (h : Ready b s lo k id total) (start : Start b s u lo k)
    (step : Probe.Post u v k id assigned) :
    Buddy.Vacant v.mem k (if assigned then id else 0) total := by
  have lay := PushFront.layout p h.frame h.insert.small
  have keep (off : PAddr) (ok : off ∈ [0,8,16,24]) (sep : apart 24 8 off 8)
      (old : Word s.mem (PushFront.field k off) 8 0) :
      Word v.mem (PushFront.field k off) 8 0 :=
    step.keep (start.field p h.frame h.insert.small old ok)
      (lay.pair 24 off (by decide) ok sep) (.inl (lay.afterCounter off ok))
      (.inl (Nat.le_trans (by decide +kernel) (lay.afterCounter off ok)))
  exact ⟨keep 0 (by decide) (by decide) h.vacant.head,
    keep 8 (by decide) (by decide) h.vacant.tail,
    keep 16 (by decide) (by decide) h.vacant.length,step.ident,
    step.keep (start.keep p h.frame h.vacant.total) (.inl (lay.beforeTotal 24))⟩

theorem ownedAfter {m n : Memory} (old : Enlist.Owned b m lo k)
    (keep : ∀ {j : Nat} {x : PAddr}, Word m (Slot.pa b lo j) 8 x →
      j < 8 → Word n (Slot.pa b lo j) 8 x) : Enlist.Owned b n lo k := by
  exact ⟨keep old.first (by decide),keep old.second (by decide),
    keep old.order (by decide),keep old.tag (by decide),
    keep old.ref (by decide),keep old.vtable (by decide)⟩

theorem preserved (lay : PushFront.Layout b lo k) (old : Enlist.Owned b u.mem lo k)
    (step : Probe.Post u v k id assigned) : Enlist.Owned b v.mem lo k := by
  have keep {j : Nat} {x : PAddr} (word : Word u.mem (Slot.pa b lo j) 8 x)
      (ok : j < 8) : Word v.mem (Slot.pa b lo j) 8 x :=
    step.keep word (.inl (lay.before 24 j (by decide) ok))
      (.inl (Nat.le_trans (by decide +kernel) (lay.upperAt j ok)))
      (.inl (Nat.le_trans (by decide +kernel) (lay.upperAt j ok)))
  exact ownedAfter old keep

theorem pushReady (p : Plan b) (h : Ready b s lo k id total) (start : Start b s u lo k)
    (step : Probe.Post u v k id assigned) :
    PushFront.Ready b s.regs v lo k assigned id total := by
  have lay := PushFront.layout p h.frame h.insert.small
  have args := start.inputs h
  refine ⟨(step.keeps 2 (by decide)).trans args.sp,(step.keeps 3 (by decide)).trans start.gp,
    (step.keeps 9 (by decide)).trans args.cursor,(step.keeps 19 (by decide)).trans args.size,
    (step.keeps 27 (by decide)).trans args.set,?_,h.insert.ret,h.insert.spAt,?_,
    h.frame,h.insert.small,preserved lay start.owned step,vacant p h start step,step.counter⟩
  · obtain ⟨_,_,scratch,inc,change⟩ := step.trace
    exact (probed lay inc change).saved lay ((start.saved lay).keep scratch)
  obtain ⟨_,_,scratch,inc,change⟩ := step.trace
  exact fun hit => change.has (inc.has (scratch.has (start.space hit)))

end M0.Runtime.FrameAllocator.PushChunk
