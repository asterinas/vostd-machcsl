import M0.Runtime.Kspace.Table.Boot.Lock

/-! Retain the root metadata and the allocator vtable up to the first
loop iteration. The level byte is consumed by a later LBU. The preemption count
and the lock word are retained independently of the unused bytes. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode

structure Opened (b : BootConfig) (s t : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  trace : ∃ u v, Claim.Post b s u a (sp+8) ∧ Clear.Isolated u v a ∧ Held b v t a sp x

structure Root (img : Image) (b : BootConfig) (t : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  live : Enter.Live t a sp 256
  data : Word t.mem (Slot.pa b a 0) 4 (Store.sw.value Dispatch.level4)
  lock : ∃ y : BitVec 32, Word t.mem (Claim.flag b a) 4 (y ^^^ 1) ∧ y &&& 255 = 0
  count : Word t.mem (Slot.pa b a 5) 8 1
  counter : Word t.mem preemptPA 4 (x+1)
  gp : t.regs.get 3 = KA.cpuLocal
  ro : ReadOnly img t.mem

theorem rootBelow (l : Enter.Layout sp) : (physical sp).toNat + 32 ≤ initRoPA.toNat := by
  have endAt : (physical (sp+24)).toNat + 8 ≤ initStackPA.toNat + initStackSize :=
    (View.inside_iff.mpr l.index.2).2
  rw [l.third] at endAt
  exact Nat.le_trans (by omega : (physical sp).toNat + 32 ≤ initStackPA.toNat + initStackSize)
    (by decide +kernel)

theorem root (p : Plan b) (layout : Enter.Layout sp) (h : Client b s a sp x) (ro : ReadOnly img s.mem)
    (out : Opened b s t a sp x) : Root img b t a sp x := by
  obtain ⟨u,v,claim,clear,held⟩ := out.trace
  obtain ⟨w,z,y,guard,locked,free,rfl,ready⟩ := held.trace
  have stores := Enter.setupWrites z a sp
  have gp := (clear.keep 3 (by decide)).trans (retained p h claim).1
  obtain ⟨counter,inc⟩ := guard.primary gp
  have frame := h.ready.frame
  have pub := claim.published
  rw [← clear.mem] at pub
  have init := pub.keep p frame inc (by decide +kernel)
  have data := init.data
  rw [Claim.first,Claim.metadata,h.metadata] at data
  have high := frame.afterDataAt p 0 (by decide)
  have flag := Claim.flagPos p frame
  have after : Input.Tail.apPA.toNat ≤ (Claim.flag b a).toNat := by omega
  have last := Claim.position p frame 5
  have below := rootBelow layout
  have gap := Nat.le_trans below (by decide +kernel : initRoPA.toNat ≤ preemptPA.toNat)
  have untouched {q : PAddr} {k} (lo : Input.Tail.apPA.toNat ≤ q.toNat) :
      apart (physical sp) 32 q k := .inl (Nat.le_trans below (Nat.le_trans (by decide +kernel) lo))
  refine ⟨Enter.setupLive ready,
    stores.keep (locked.writes.keep data (.inr (by omega))) (untouched high),
    ⟨y,stores.keep locked.word (untouched after),free⟩,
    stores.keep (locked.writes.keep init.count (.inl (by omega))) (untouched (by omega)),
    stores.keep (locked.writes.keep counter (.inr (Nat.le_trans (by decide +kernel) after)))
      (.inl gap),
    (Enter.setupKeeps z a sp 3 (by decide)).trans ((locked.keeps 3 (by decide)).trans
      ((guard.keeps 3 (by decide)).trans gp)),?_⟩
  obtain ⟨_,write,store⟩ := claim.writes
  have before : ReadOnly img u.mem := constantsAfter (constantsAfter ro write (.inr (Nat.le_trans (by decide +kernel) high)))
    store (.inl (by rw [layout.first]; omega))
  rw [← clear.mem] at before
  intro _ _ inside
  exact constantsAfter (constantsAfter (constantsAfter before inc) locked.writes
    (.inr (Nat.le_trans (by decide +kernel) after))) stores (.inl below) inside

theorem Root.level [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (h : Root img b t a sp x) (p : Plan b) (f : Slot.Frame b a) :
    owns (GF := GF) t.mem ⊢ ⌜Word t.mem (Slot.pa b a 0 + 3) 1 4⌝ :=
  Segment.subword (i := 3) h.data
    (Slot.fieldNat (i := 3) (f.paAligned p _ (by decide)) (by decide)) (by decide)

end M0.Runtime.Kspace.Table.Boot
