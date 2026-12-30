import M0.Runtime.Kspace.Table.Boot.Linear.Reattach
import M0.Runtime.Kspace.Table.Boot.Linear.Medium
import M0.Runtime.Kspace.Table.DirectMap.Resume.Link

/-! Install the second returned guard in the previously inactive
level-one slot. The 4 KiB request now matches the cursor level, so
the mapper checks its selected PTE and calls replace_cur_entry. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s u t v w z j y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

theorem Reattached.regs (h : Reattached img b w j r a word)
    (deep : Deeper b z w (newPage b r a)) : ResumeRegs b j := by
  obtain ⟨_,down,vacant⟩ := deep.trace
  obtain ⟨_,_,_,_,restored,_⟩ := h.fields
  apply deep.regs.transfer
  intro k hit
  have safe : ∀ i ∈ ([8,9,18,19,20,21,22,23,24,25,26] : List (BitVec 5)),
      i ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] ∧
      i ∉ [1,10,11,12,13,14] ∧ i ∉ [10,12,13,14,15] := by decide +kernel
  obtain ⟨one,two,three⟩ := safe k hit
  exact (restored k one).trans ((vacant.keeps k two).trans (down.keeps k three))

theorem Reattached.read (h : Reattached img b w j r a word)
    (deep : Deeper b z w (newPage b r a)) {q : PAddr} {k : Nat} {val : BitVec (8*k)}
    (old : Read imageBank z.mem q k val)
    (lo : (physical entrySP).toNat + 24 ≤ (physical q).toNat := by decide +kernel)
    (hi : (physical q).toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
    Read imageBank j.mem q k val := by
  obtain ⟨_,down,vacant⟩ := deep.trace
  obtain ⟨_,_,_,_,_,_,done,back⟩ := h.trace
  rw [← down.mem] at old
  rw [back.mem]
  exact ⟨old.1,done.keep (vacant.writes.keep old.2 (.inl lo)) lo hi⟩

theorem Reattached.resume (attached : Reattached img b w j r a word) (p : Plan b)
    (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) :
    Resume.Ready j (Stack.addr cursorDepth + 48) (Slot.va (nestedPage b r a) 0)
      (tailPage b).tag .second := by
  have regs := attached.regs deep
  have obj := (h.cursor p entry small).1.object
  have inactive := obj.tag 0 (by decide)
  rw [Cursor.New.Pack.active,Cursor.New.Pack.selected,small] at inactive
  obtain ⟨payload,prev⟩ := obj.payload 0 (by decide)
  obtain ⟨_,level,guard⟩ := post.writes
  obtain ⟨tag,value,_⟩ := attached.fields
  refine ⟨regs.cursor,tag,value,regs.tag,regs.levelMax,regs.one,attached.read deep post.level,
    attached.read deep ⟨inactive.1,?_⟩,payload,?_⟩
  · exact guard.keep (level.keep inactive.2 (by decide +kernel)) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact attached.read deep ⟨prev.1,guard.keep (level.keep prev.2 (by decide +kernel))
    (by decide +kernel)⟩

theorem baseIndex (base : Cursor.Range b.limit) :
    Check.shiftedLevel .base (direct (offset (count b))) &&& 511 = Table.Enter.ord 0 := by
  have align := aligned base (Nat.le_refl (count b))
  change (direct (offset (count b)) >>> (12 : Nat)) &&& 511 = BitVec.ofNat 64 0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  change ((direct (offset (count b))).toNat / 2^12 &&& (2^9-1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

def afterSecondRows := DirectMap.Resume.rows ++ mediumRows

theorem afterSecondIncluded : afterSecondRows ⊆ DirectMap.Resume.rows ++ (mediumRows ++ deeperRows) := by
  intro row hit
  simp only [afterSecondRows,List.mem_append] at hit ⊢
  exact hit.elim Or.inl (fun slot => Or.inr (Or.inl slot))

structure AfterSecond (b : BootConfig) (j y : State) (child : PAddr) : Prop where
  trace : ∃ v, Resume.Post j v (Stack.addr cursorDepth + 48) (Slot.va child 0) .second ∧
    CheckedSlot b v y child .base

theorem afterSecond [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
    (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (base : tailPage b = .base)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) (attached : Reattached img b w j r a word) :
    ∃ y, Binary.path phys K cpu cfg Vacancy.resumePC
      iprop(j.own cpu ∗ nestedPages b real r a word) afterSecondRows KA.replaceEntry
      iprop(y.own cpu ∗ nestedPages b real r a word) ∧ AfterSecond b j y (nestedPage b r a) := by
  obtain ⟨v,resume,step⟩ := Resume.run cpu hc image access
    (attached.resume p h entry small post deep) (by constructor <;> decide +kernel)
  rw [show Resume.exitPC .second (tailPage b).tag = Check.entry by rw [base]; rfl] at resume
  obtain ⟨_,_,sp,gp,_,space,_⟩ := attached.fields
  have start := attached.read deep (h.afterResume p entry small post).1.start
  obtain ⟨guard,room⟩ := nextGuard step start space
  obtain ⟨_,_,_,second,_,_,_,_⟩ := attached.trace
  obtain ⟨_,_,_,fresh,_,served⟩ := second.pick
  obtain ⟨y,path,done⟩ := mediumAt cpu hc image access ram ((attached.regs deep).after step)
    base ((step.keeps 2 (by decide)).trans sp) ((step.keeps 3 (by decide)).trans gp)
    guard room served.input.frame fresh.2.1 (baseIndex (Cursor.Range.ofPlan p cov))
  refine ⟨y,?_,v,step,done⟩
  have chain := (resume.frame (block (nestedPage b r a) 4096 (fun _ => 0))).append path
  unfold nestedPages
  apply (chain.frame iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    nestedRest b real r a word)).consequence
  · iintro ⟨Hj,Hparent,Hchild,Hrest⟩
    iframe Hj Hchild Hparent Hrest
  iintro ⟨⟨Hy,Hchild⟩,Hparent,Hrest⟩
  iframe Hy Hparent Hchild Hrest

end M0.Runtime.Kspace.Table.Boot.Linear
