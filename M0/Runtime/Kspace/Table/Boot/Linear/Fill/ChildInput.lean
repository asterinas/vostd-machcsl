import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Resume

/-! Preserve the live mapping request, iterator spill slots, ISA cells
and fresh descriptor across the allocation and descent. The descriptor
belongs to the new 4 KiB table. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open PadIntegral (Read)
open Report (Word)

/-- The callback changes a 24-byte entry below the mapper's saved
registers. Recover its original caller independently of the page size. -/
theorem Published.request (h : Published img b s z r a word) :
    DirectMap.Enter.RequestFor z.mem cursorDepth .base (pos b (slots b)) ∧
    DirectMap.Enter.Saved cursorDepth s.regs z.mem := by
  obtain ⟨_,_,_,_,deep,_,_,_,_,_,_,done,back⟩ := h.trace
  obtain ⟨u,d,enter,down,vacant⟩ := deep.trace
  have send {va : PAddr} {k : Nat} {val : BitVec (8*k)} (old : Read imageBank u.mem va k val)
      (lo : (physical entrySP).toNat + 24 ≤ (physical va).toNat := by decide +kernel)
      (hi : (physical va).toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      Read imageBank z.mem va k val := by
    have mem : d.mem = u.mem := down.mem
    rw [← mem] at old
    rw [back.mem]
    exact ⟨old.1,done.keep (vacant.writes.keep old.2 (.inl lo)) lo hi⟩
  have req := enter.request
  refine ⟨⟨send req.present,send req.level,send req.flags,send req.kind,send req.address⟩,?_⟩
  intro c hit
  have bounds : ∀ j ∈ DirectMap.Enter.slots,
      (physical entrySP).toNat + 24 ≤
        (physical (DirectMap.Enter.sp cursorDepth + j.2.signExtend 64)).toNat ∧
      (physical (DirectMap.Enter.sp cursorDepth + j.2.signExtend 64)).toNat + 8 ≤
        initStackPA.toNat + initStackSize := by decide +kernel
  exact send (enter.saved c hit) (bounds c hit).1 (bounds c hit).2

private theorem isaAfterDescriptor {m n : Memory} {child q : PAddr} {k : Nat} (p : Plan b)
    (frame : Slot.Frame b child) (isa : PTE.Encode.ISA m word) (edit : Writes m n q k)
    (low : (Slot.pa b child 0).toNat ≤ q.toNat) : PTE.Encode.ISA n word := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) low
  exact ⟨edit.keep isa.armed (.inr (Nat.le_trans (by decide +kernel) high)),
    edit.keep isa.mask (.inr (Nat.le_trans (by decide +kernel) high))⟩

theorem Published.descriptor (h : Published img b s z r a word) (p : Plan b) :
    ClaimedChild b z.mem (nestedPage b r a) 2 ∧ PTE.Encode.ISA z.mem word := by
  obtain ⟨_,_,t,_,_,live,hit,_,packed,input,store,_,back⟩ := h.trace
  obtain ⟨_,_,_,_,diff,served⟩ := hit.pick
  have frame := served.input.frame
  have fresh := ClaimedChild.ofPacked p frame packed
  have keep : PTE.Encode.ISA t.mem word := by
    obtain ⟨_,step,encoded⟩ := packed.trace
    obtain ⟨_,_,claim,lock,_⟩ := step.trace
    obtain ⟨_,one,two⟩ := claim.writes
    obtain ⟨_,four,five⟩ := encoded.writes
    exact AllocEntry.Success.preserveClaim (P := fun m => PTE.Encode.ISA m word)
      p callRoom (by decide +kernel) frame one two lock.writes four five
      (served.isa cacheRoom.lower live.state.isa) (fun isa edit low => isa.stack edit low)
      (fun isa edit lo _ => isaAfterDescriptor p frame isa edit lo)
  obtain ⟨_,copy,inc⟩ := store.writes
  have distinct := AllocEntry.Success.slotsApart p frame input.valid (Ne.symm diff)
  rw [back.mem]
  refine ⟨(fresh.stack p copy (by decide +kernel)).keep p inc ?_,
    isaAfterDescriptor p input.valid (keep.stack copy (by decide +kernel)) inc (Nat.le_refl _)⟩
  unfold apart at distinct ⊢
  omega

theorem ResumedChild.facts (h : ResumedChild img b s y r a word) (p : Plan b) :
    ClaimedChild b y.mem (nestedPage b r a) 2 ∧ PTE.Encode.ISA y.mem word ∧
    DirectMap.Enter.RequestFor y.mem cursorDepth .base (pos b (slots b)) ∧
    DirectMap.Enter.Saved cursorDepth s.regs y.mem ∧ y.regs.get 3 = KA.cpuLocal := by
  obtain ⟨z,v,_,pub,step,check,call⟩ := h.trace
  obtain ⟨frame,isa⟩ := pub.descriptor p
  obtain ⟨req,saved⟩ := pub.request
  have request := requestAfterResume step req
  have gp := call.gp.trans ((check.keeps 3 (by decide)).trans
    ((step.keeps 3 (by decide)).trans pub.fields.2.2.2.1))
  obtain ⟨_,level,guard⟩ := step.writes
  rw [call.mem.trans check.mem]
  refine ⟨(frame.stack p level (by decide +kernel)).stack p guard (by decide +kernel),
    (isa.stack level (by decide +kernel)).stack guard (by decide +kernel),request,?_,gp⟩
  intro c hit
  have low : ∀ j ∈ DirectMap.Enter.slots,
      (physical (DirectMap.Enter.sp cursorDepth + j.2.signExtend 64)).toNat + 8 ≤
        (physical (Stack.addr cursorDepth + 48)).toNat := by decide +kernel
  have old := saved c hit
  exact ⟨old.1,guard.keep (level.keep old.2 (.inr (Nat.le_trans (low c hit)
    (by decide +kernel)))) (.inr (low c hit))⟩

abbrev ChildVisit (y v : State) (b : BootConfig) :=
  SlotVisit y v .base (pos b (slots b)) 0

theorem ResumedChild.insert [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (h : ResumedChild img b s y r a word)
    (p : Plan b) (visit : ChildVisit y v b) :
    owns (GF := GF) v.mem ⊢ ⌜Install.Insert.Ready b v (nestedPage b r a) .base
      (pos b (slots b)) word 0 0⌝ := by
  obtain ⟨child,isa,request,_⟩ := h.facts p
  obtain ⟨input,region⟩ := h.input
  obtain ⟨_,_,_,pub,_,_,call⟩ := h.trace
  have edit := PTE.Return.visitWrites cursorRoom (by decide +kernel) visit
  have fresh := child.stack p edit (by decide +kernel)
  have item := requestKeep request edit (by decide +kernel)
  have packed : Word v.mem (Slot.pa b (nestedPage b r a) 0) 4 0x01000000 := fresh.data
  have byte := Segment.subword (GF := GF) (i := 3) packed
    (Slot.fieldNat (i := 3) (fresh.frame.paAligned p 0 (by decide)) (by decide)) (by decide)
  iintro Hm
  ihave %level := byte $$ Hm
  ihave %zero := Table.Lock.half (GF := GF) packed $$ Hm
  ipureintro
  exact ⟨vacantInput call input visit item fresh.frame level zero,
    isa.stack edit (by decide +kernel),(fits pub.cursor.small (Nat.le_refl _)).guard,region,by decide⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
