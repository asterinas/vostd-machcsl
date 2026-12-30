import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Publish

/-! The last descent installs the level-one guard and checks slot zero
at the current 2 MiB boundary. The fresh table is unchanged on entry to
replace_cur_entry. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

def resumeRows := DirectMap.Resume.rows ++ mediumRows

theorem resumeIncluded : resumeRows ⊆ continuedRows := by
  intro row hit
  apply List.mem_append_left
  apply List.mem_append_right
  rcases List.mem_append.mp hit with resume | check
  · exact List.mem_append_left _ resume
  exact List.mem_append_right _ (mediumIncluded check)

theorem Published.cursor (h : Published img b s z r a word) :
    TailCursor b z.mem r a (pos b (slots b)) := by
  obtain ⟨_,_,_,_,deep,_,_,_,_,_,_,done,back⟩ := h.trace
  rw [back.mem]
  apply deep.cursor.keep
  intro q k val old lo hi
  exact done.keep old (Nat.le_trans (by decide +kernel) lo) (Nat.le_trans hi (by decide +kernel))

theorem Published.regs (h : Published img b s z r a word) :
    Check.ReadyFor z .base cursorDepth ∧ z.regs.get 9 = Stack.addr cursorDepth + 208 ∧
    z.regs.get 23 = 3 ∧ z.regs.get 24 = 1 := by
  obtain ⟨w,_,_,_,deep,_,_,_,_,_,_,done,back⟩ := h.trace
  obtain ⟨u,_,enter,down,vacant⟩ := deep.trace
  have keep (k : BitVec 5) (hit : k ∈ [8,9,20,21,22,23,24]) :
      z.regs.get k = (Down.initial u cursorDepth).regs.get k := by
    have safe : ∀ i ∈ ([8,9,20,21,22,23,24] : List (BitVec 5)),
        i ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] ∧
        i ∉ [1,10,11,12,13,14] ∧ i ∉ [10,12,13,14,15] := by decide +kernel
    obtain ⟨one,two,three⟩ := safe k hit
    exact (back.caller done.ready k one).trans ((vacant.keeps k two).trans (down.keeps k three))
  exact ⟨⟨(keep 8 (by decide)).trans enter.cursor,(keep 21 (by decide)).trans enter.tag,
    (keep 20 (by decide)).trans enter.factor,(keep 22 (by decide)).trans enter.bias⟩,
    (keep 9 (by decide)).trans enter.arg,keep 23 (by decide),keep 24 (by decide)⟩

theorem Published.resumeReady (h : Published img b s z r a word) (more : residue b ≠ 0) :
    Resume.Ready z (Stack.addr cursorDepth + 48) (Slot.va (nestedPage b r a) 0) Page.base.tag .second := by
  have cursor := h.cursor
  obtain ⟨_,obj,read⟩ := cursor.source
  have tag := obj.tag 0 (by decide)
  rw [Cursor.New.Pack.active,Cursor.New.Pack.selected,cursor.small] at tag
  obtain ⟨payload,old⟩ := obj.payload 0 (by decide)
  obtain ⟨check,_,max,one⟩ := h.regs
  obtain ⟨ok,ptr,_⟩ := h.fields
  have level := cursor.fields.level
  rw [tailPage,ite_eq_left (medium more)] at level
  refine ⟨check.cursor,ok,ptr,check.level,max,one,level,?_,payload,?_⟩
  · exact read tag ⟨by decide +kernel,by decide +kernel,by decide +kernel,.inl (medium more)⟩
  rw [BitVec.add_assoc]
  exact read old ⟨by decide +kernel,by decide +kernel,by decide +kernel,.inl (medium more)⟩

theorem zeroIndex (base : Cursor.Range b.limit) (more : residue b ≠ 0) :
    Check.shiftedLevel .base (direct (pos b (slots b))) &&& 511 = Table.Enter.ord 0 := by
  have align := aligned base (Nat.le_refl (slots b))
  rw [tailPage,ite_eq_left (medium more)] at align
  change (direct (pos b (slots b))).toNat % 2^21 = 0 at align
  change (direct (pos b (slots b)) >>> (12 : Nat)) &&& 511 = BitVec.ofNat 64 0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    show (511 : PAddr).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

structure ResumedChild (img : Image) (b : BootConfig) (s y : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ z v u, Published img b s z r a word ∧
    Resume.Post z v (Stack.addr cursorDepth + 48) (Slot.va (nestedPage b r a) 0) .second ∧
    Check.Checked v u .base 0 false ∧ SlotBranch u y

theorem ResumedChild.published (h : ResumedChild img b s y r a word) :
    ∃ z, Published img b s z r a word := by
  obtain ⟨z,_,_,pub,_⟩ := h.trace
  exact ⟨z,pub⟩

theorem ResumedChild.input (h : ResumedChild img b s y r a word) :
    Replace.Input y (nestedPage b r a) callDepth .base (Stack.addr cursorDepth + 48)
      (direct (pos b (slots b))) ∧ Memset.Region b.ram (nestedPage b r a) 4096 := by
  obtain ⟨z,v,_,pub,step,check,call⟩ := h.trace
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := pub.trace
  obtain ⟨_,_,_,fresh,_,served⟩ := hit.pick
  obtain ⟨_,_,_,_,space,_⟩ := pub.fields
  obtain ⟨guard,room⟩ := nextGuard step pub.cursor.fields.start space
  have level := step.level
  rw [← call.mem.trans check.mem] at guard room level
  exact ⟨replaceInput call guard level room served.input.frame,fresh.2.1⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem resumed (h : Published img b s z r a word) (more : residue b ≠ 0) :
    ∃ y, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Vacancy.resumePC
      iprop(z.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0))
      resumeRows KA.replaceEntry
      iprop(y.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0)) ∧
      ResumedChild img b s y r a word := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨v,path,step⟩ := Resume.run cpu hc image access (h.resumeReady more)
    (by constructor <;> decide +kernel)
  rw [show Resume.exitPC .second Page.base.tag = Check.entry by rfl] at path
  obtain ⟨prior,arg,_⟩ := h.regs
  have ready : Check.ReadyFor v .base cursorDepth :=
    ⟨(step.keeps 8 (by decide)).trans prior.cursor,(step.keeps 21 (by decide)).trans prior.level,
      (step.keeps 20 (by decide)).trans prior.factor,(step.keeps 22 (by decide)).trans prior.bias⟩
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := h.trace
  obtain ⟨_,_,_,fresh,_,served⟩ := hit.pick
  obtain ⟨_,_,sp,_,space,_⟩ := h.fields
  have guard := (nextGuard step h.cursor.fields.start space).1
  obtain ⟨y,call,u,check,branch⟩ := inspectVacant cpu hc image access ram ready
    ((step.keeps 2 (by decide)).trans sp) ((step.keeps 9 (by decide)).trans arg)
    guard served.input.frame fresh.2.1 (zeroIndex (Cursor.Range.ofPlan p cov) more)
    (by decide) (fun _ => 0) (Table.Enter.selectedZero _)
  exact ⟨y,(path.frame _).append call,z,v,u,h,step,check,branch⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
