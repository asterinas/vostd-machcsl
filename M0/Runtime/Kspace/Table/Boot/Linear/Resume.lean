import M0.Runtime.Kspace.Table.Boot.Linear.Attach
import M0.Runtime.Kspace.Table.DirectMap.Resume.Spec

/-! The return to CursorMut::map recovers the original mapping
arguments and the guard array. The inactive guard's payload is
readable but has no prescribed value. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Attached.frame (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    ∃ z, CallFrame b u z a (newPage b r a) ∧ Back z t (newPage b r a) := by
  obtain ⟨z,⟨_,encoded,store⟩,back⟩ := h.trace
  exact ⟨z,encoded.callFrame p entry small store,back⟩

theorem Attached.keep (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    {q : PAddr} {k : Nat} {val : BitVec (8*k)} (old : Report.Word u.mem q k val)
    (lo : (physical entrySP).toNat + 24 ≤ q.toNat) (hi : q.toNat+k ≤ initStackPA.toNat + initStackSize) :
    Report.Word t.mem q k val := by
  obtain ⟨_,frame,back⟩ := h.frame p entry small
  rw [back.mem]
  exact frame.keep old lo hi

theorem Attached.cursor (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    Cursor.New.Return.Positioned t.mem (a+4096) b.limit cursorDepth
      (Stack.addr cursorDepth + 48) (direct (offset (count b))) ∧ Walk.StackSpace t.mem := by
  constructor
  · apply entry.live.cursor.keep cursorRoom
    intro loc width val old lo hi
    exact h.keep p entry small old (Nat.le_trans (by decide +kernel) lo)
      (Nat.le_trans hi (by decide +kernel))
  obtain ⟨_,frame,back⟩ := h.frame p entry small
  rw [back.mem]
  exact frame.space

/-- The request and all twelve saved registers of the mapper are above
the 24-byte entry. The words below that boundary may have changed. -/
theorem Attached.request (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    DirectMap.Enter.Request t.mem cursorDepth b.limit (offset (count b)) (tailPage b) ∧
    ∃ src, Result img b s src r a x word ∧ DirectMap.Enter.Saved cursorDepth src.regs t.mem := by
  obtain ⟨src,result,enter⟩ := entry.trace
  rw [ite_eq_right rest] at enter
  have send {va : PAddr} {k : Nat} {val : BitVec (8*k)}
      (old : PadIntegral.Read imageBank u.mem va k val)
      (lo : (physical entrySP).toNat + 24 ≤ (physical va).toNat := by decide +kernel)
      (hi : (physical va).toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      PadIntegral.Read imageBank t.mem va k val :=
    ⟨old.1,h.keep p entry small old.2 lo hi⟩
  have req := enter.request
  refine ⟨⟨send req.present,send req.level,send req.flags,send req.kind,send req.address⟩,
    src,result,?_⟩
  intro c hit
  have bounds : ∀ j ∈ DirectMap.Enter.slots,
      (physical entrySP).toNat + 24 ≤
        (physical (DirectMap.Enter.sp cursorDepth + j.2.signExtend 64)).toNat ∧
      (physical (DirectMap.Enter.sp cursorDepth + j.2.signExtend 64)).toNat + 8 ≤
        initStackPA.toNat + initStackSize := by decide +kernel
  exact send (enter.saved c hit) (bounds c hit).1 (bounds c hit).2

structure ResumeRegs (b : BootConfig) (t : State) : Prop where
  cursor : t.regs.get 8 = Stack.addr cursorDepth + 48
  arg : t.regs.get 9 = Stack.addr cursorDepth + 208
  token : t.regs.get 18 = Stack.addr cursorDepth + 327
  location : t.regs.get 19 = Cursor.location
  factor : t.regs.get 20 = (tailPage b).factor
  tag : t.regs.get 21 = (tailPage b).tag
  bias : t.regs.get 22 = Clear.delta
  levelMax : t.regs.get 23 = 3
  one : t.regs.get 24 = 1
  mask : t.regs.get 25 = Cursor.Dfs.Start.ppnMask
  metaPtr : t.regs.get 26 = Borrow.Setup.metaBase

theorem Attached.regs (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) : ResumeRegs b t := by
  obtain ⟨_,frame,back⟩ := h.frame p entry small
  obtain ⟨q,_,down,vacant,ready⟩ := frame.caller
  obtain ⟨_,_,enter⟩ := entry.trace
  rw [ite_eq_right rest] at enter
  have kept (k : BitVec 5) (hit : k ∈ [8,9,18,19,20,21,22,23,24,25,26]) :
      t.regs.get k = q.regs.get k := by
    have safe : ∀ j ∈ ([8,9,18,19,20,21,22,23,24,25,26] : List (BitVec 5)),
        j ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] ∧ j ∉ [1,10,11,12,13,14] :=
      by decide +kernel
    obtain ⟨one,two⟩ := safe k hit
    exact (back.caller ready k one).trans (vacant.keeps k two)
  exact ⟨(kept 8 (by decide)).trans ((down.keeps 8 (by decide)).trans enter.cursor),
    (kept 9 (by decide)).trans ((down.keeps 9 (by decide)).trans enter.arg),
    (kept 18 (by decide)).trans down.token,(kept 19 (by decide)).trans down.location,
    (kept 20 (by decide)).trans ((down.keeps 20 (by decide)).trans enter.factor),
    (kept 21 (by decide)).trans ((down.keeps 21 (by decide)).trans enter.tag),
    (kept 22 (by decide)).trans ((down.keeps 22 (by decide)).trans enter.bias),
    (kept 23 (by decide)).trans down.levelMax,(kept 24 (by decide)).trans down.one,
    (kept 25 (by decide)).trans down.mask,(kept 26 (by decide)).trans down.metaPtr⟩

theorem Attached.resume (h : Attached img b s u t r a word) (p : Plan b)
    (_cov : Descriptor.covered b) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    DirectMap.Resume.Ready t (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0)
      (tailPage b).tag .third := by
  have reg := h.regs p entry small rest
  have obj := (h.cursor p entry small).1.object
  obtain ⟨ok,ptr,_⟩ := h.fields
  refine ⟨reg.cursor,ok,ptr,reg.tag,reg.levelMax,reg.one,?_,?_,?_⟩
  · have level := obj.level
    simp only [Cursor.New.Pack.directGuard,Cursor.level,small,Bool.false_eq_true,ite_false] at level
    exact level
  · have tag := obj.tag 1 (by decide)
    rw [Cursor.New.Pack.active,Cursor.New.Pack.selected,small] at tag
    exact tag
  rw [BitVec.add_assoc]
  exact obj.payload 1 (by decide)

end M0.Runtime.Kspace.Table.Boot.Linear
