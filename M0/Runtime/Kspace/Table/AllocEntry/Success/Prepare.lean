import M0.Runtime.Kspace.Table.AllocEntry.Success.Effect
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Link
import M0.Runtime.Kspace.Table.AllocEntry.Zero.Link
import M0.Runtime.Kspace.Table.AllocEntry.EncodeChild.Link

/-! The lock changes bytes 4 through 7 only. In particular the level
loaded by entry construction is the level that was published by the
descriptor claim. The parent page remains outside the child operation. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v w : State} {root a : PAddr} {d i : Nat}
    {l : BitVec 8} {n : BitVec 16} {x : BitVec 32}

structure Fresh (b : BootConfig) (t v : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  trace : ∃ u x, Claimed.Post b t u a d l ∧ Zero.Post b u v a x ∧ x &&& 255 = 0

structure Packed (b : BootConfig) (t w : State) (a : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  trace : ∃ v, Fresh b t v a d l ∧ EncodeChild.Post v w a d

/-- Encoding needs the claimed child and its stack room, independently
of how the caller represents the parent and its entry index. -/
theorem argumentsFromRequest [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (p : Plan b) (request : Claimed.Input b t a d l)
    (mapped : a.toNat + 4096 ≤ linearLimit) (lower : 16 ≤ d) (fresh : Fresh b t v a d l) :
    owns (GF := GF) v.mem ⊢ ⌜EncodeChild.Input b v a d (l-1)⌝ := by
  obtain ⟨u,x,claimed,lock,_⟩ := fresh.trace
  have frame := request.frame
  have pos := Table.Claim.flagPos p frame
  have data := lock.writes.keep claimed.data (.inr (Nat.le_of_eq pos.symm))
  have level := Segment.subword (GF := GF) (i := 3) data
    (Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)) (by decide)
  rw [Claimed.levelByte] at level
  iintro Hm
  ihave %word := level $$ Hm
  ipureintro
  exact ⟨(lock.keeps 2 (by decide)).trans claimed.clear.stack,lock.one,lock.result,lock.slot,
    lock.address,word,frame,Encode.Fits.mapped mapped frame.aligned,
    fun hit => lock.writes.has (claimed.shape.has (request.space hit)),request.room,lower⟩

theorem arguments [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (p : Plan b) (h : Input b s t root a d i l n) (fresh : Fresh b t v a d l) :
    owns (GF := GF) v.mem ⊢ ⌜EncodeChild.Input b v a d (l-1)⌝ :=
  argumentsFromRequest p h.request h.childRegion.mapped h.lower fresh

theorem Packed.preservedFromRequest (out : Packed b t w a d l) (p : Plan b)
    (parent : Slot.Frame b root) (frame : Slot.Frame b a) (distinct : a ≠ root)
    (room : Room d) (lower : 16 ≤ d) : Preserved b root d t.mem w.mem := by
  obtain ⟨v,fresh,enc⟩ := out.trace
  obtain ⟨u,x,claim,held,_⟩ := fresh.trace
  obtain ⟨_,child,temp⟩ := claim.writes
  obtain ⟨_,args,save⟩ := enc.writes
  have pos := Table.Claim.flagPos p frame
  have c := Preserved.child (d := d) p parent frame distinct child
    (Nat.le_refl _) (Nat.le_refl _)
  have staged := c.trans (Preserved.stack p parent room temp (scratch room))
  have locked := staged.trans (Preserved.child p parent frame distinct held.writes
    (by omega) (by omega))
  have scalar := locked.trans (Preserved.stack p parent room args (scratch room))
  exact scalar.trans (Preserved.stack p parent room save (encoder room lower))

theorem Packed.preserved (out : Packed b t w a d l) (p : Plan b)
    (h : Input b s t root a d i l n) : Preserved b root d t.mem w.mem :=
  out.preservedFromRequest p h.parent h.request.frame h.distinct h.request.room h.lower

theorem Packed.keeps (out : Packed b t w a d l) (k : BitVec 5)
    (hit : k ∈ [2,3,8,20,24,25,26,27]) : w.regs.get k = t.regs.get k := by
  obtain ⟨_,fresh,enc⟩ := out.trace
  obtain ⟨_,_,c,z,_⟩ := fresh.trace
  have check : ∀ j ∈ ([2,3,8,20,24,25,26,27] : List (BitVec 5)),
      j ∉ [1,10,11,12,18] ∧ j ∉ [1,5,9,10,11,12,13,14,15,16,17,21,22,23] ∧
      j ∉ [1,10,11,12,13,14,15,16,17,21] := by decide +kernel
  obtain ⟨a,b,c'⟩ := check k hit
  exact (enc.keeps k a).trans ((z.keeps k b).trans (c.keeps k c'))

theorem Packed.install (out : Packed b t w a d l) (p : Plan b)
    (h : Input b s t root a d i l n) :
    Install.Input b w root d i (Encode.encoded a 0) n := by
  have prior := out.preserved p h
  obtain ⟨_,fresh,enc⟩ := out.trace
  obtain ⟨_,_,_,held,_⟩ := fresh.trace
  have r := h.request.room
  have pos := r.pastSpills
  have endp := stackBound r
  have last := r.frame.third
  exact ⟨(out.keeps 8 (by decide)).trans h.arg,enc.encoded,
    (out.keeps 20 (by decide)).trans h.parentPtr,(enc.keeps 23 (by decide)).trans held.bias,
    ⟨h.frame.1,prior.keep h.frame.2 (.inl ⟨by omega,by omega⟩)⟩,
    ⟨h.index.1,prior.keep h.index.2 (.inl ⟨by omega,by omega⟩)⟩,
    prior.keep h.count (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),h.parent,h.rootRegion,r,
    fun hit => prior.has (h.request.space hit),h.bound⟩

end M0.Runtime.Kspace.Table.AllocEntry.Success
