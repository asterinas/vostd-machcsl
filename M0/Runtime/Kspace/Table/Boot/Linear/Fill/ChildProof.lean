import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildReturn

/-! Re-enter map at the base level, check and replace the next
vacant entry, then return through the common base-page epilogue.
The ISA mask, frame, descriptor count and slot are live invariants. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {child : PAddr} {i : Nat} {origin : Memory}

def childPages (b : BootConfig) (word : PAddr) : Nat → Bytes
  | 0 => fun _ => 0
  | i+1 => Install.page (childPages b word i) i (childPos b i) word

theorem childPageSlot (b : BootConfig) (word : PAddr) (i k : Nat) :
    Table.Enter.selected (childPages b word i) k =
      if k < i then PageEntry.value (childPos b k) (Leaf.byte word) else 0 := by
  induction i with
  | zero => exact Table.Enter.selectedZero _
  | succ i ih =>
    rw [childPages,Install.page,PTE.Write.selected,ih]
    by_cases eq : k = i
    · subst k
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self i)]
    simp only [ite_eq_right eq,show k < i+1 ↔ k < i by omega]

theorem childFirst (b : BootConfig) (word : PAddr) : childPages b word 1 = childTable b word := by
  rw [childPages,childPages,(childZero b).1,childTable]

theorem childFits (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false)
    (hi : i ≤ childSlots b) : Borrow.Encode.Fits (childPos b i) := by
  have low := count_lt small
  have size := (childRange base hi).account
  unfold count at low
  exact ⟨by omega,(childRange base hi).aligned⟩

theorem ChildReady.issued (h : ChildReady b s child word i origin) (base : Cursor.Range b.limit)
    (hi : i < childSlots b) :
    ∃ u, Invoke.Next.Ready u cursorDepth (childPos b i) (direct (childPos b i)) (childLeft b i) .base ∧
      Invoke.Next.Post u s cursorDepth (childPos b i) (direct (childPos b i)) (childLeft b i) .base := by
  obtain ⟨_,post⟩ := h.test
  obtain ⟨ne,eq⟩ := childMore base hi
  rw [Loop.Post,ite_eq_right ne] at post
  obtain ⟨u,request,_,_,sent⟩ := post
  rw [eq] at request sent
  exact ⟨u,request,sent⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem visitChild (h : ChildReady b s child word i origin) (more : residue b ≠ 0)
    (hi : i < childSlots b) :
    ∃ y v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (Loop.targetPC (childLeft b i)) iprop(s.own cpu ∗ block child 4096 (childPages b word i))
      callRows KA.pteReplace iprop(v.own cpu ∗ block child 4096 (childPages b word i)) ∧
      ChildCall b s y v child word i origin := by
  have base := Cursor.Range.ofPlan p cov
  have access := Tree.access cpu hc b rsw
  have le := Nat.le_of_lt hi
  obtain ⟨ne,eq⟩ := childMore base hi
  obtain ⟨u,request,sent⟩ := h.issued base hi
  have entry := DirectMap.Enter.fromRequestFor cursorRoom (childRange base le) (by decide +kernel)
    ne eq sent h.cursor.fields (by decide +kernel)
  obtain ⟨z,beginPath,out⟩ := DirectMap.Enter.runFor cpu hc image access entry
  rw [DirectMap.Enter.targetFor_same] at beginPath
  have desc := h.descriptor.keep p out.writes (by decide +kernel)
  have kept := h.keeps.stack out.writes (by decide +kernel)
    (fun old ok => out.writes.keep old (.inl (Nat.le_trans (by decide +kernel) ok.1)))
  have cursor : ChildCursor b z.mem child (childPos b i) :=
    h.cursor.keep fun old lo _ => out.writes.keep old (.inl (Nat.le_trans (by decide +kernel) lo))
  have ready : Check.ReadyFor z .base cursorDepth := ⟨out.cursor,out.tag,out.factor,out.bias⟩
  have idx := childIndex base more le
  have size := Nat.lt_trans hi (childBound b)
  have empty : Table.Enter.selected (childPages b word i) i = 0 := by
    rw [childPageSlot,ite_eq_right (Nat.lt_irrefl i)]
  obtain ⟨y,read,w,test,branch⟩ := inspectVacant cpu hc image access ram ready out.stack out.arg
    cursor.active desc.frame desc.region idx size _ empty
  have same := branch.mem.trans test.mem
  have space : Walk.StackSpace z.mem := out.space
  have saved := out.saved
  have req := out.request
  rw [← same] at cursor desc space saved req kept
  have input := replaceInput branch cursor.active cursor.fields.level space desc.frame
  obtain ⟨v,path,seen⟩ := Replace.atLevel cpu hc image access ram
    input desc.region (childPages b word i) idx size
  rw [empty] at seen
  rw [Loop.targetPC,ite_eq_right ne]
  have gp := branch.gp.trans ((test.keeps 3 (by decide)).trans ((out.keeps 3 (by decide)).trans h.gp))
  have edit := PTE.Return.visitWrites cursorRoom (by decide +kernel) seen
  have after := desc.keep p edit (by decide +kernel)
  have pre := vacantInput branch input seen (requestKeep req edit (by decide +kernel))
    after.frame after.level after.count
  exact ⟨y,v,((beginPath.frame _).append read).append path,⟨u,request,sent⟩,cursor,saved,gp,
    ⟨w,branch⟩,seen,⟨pre,after.isa,(childFits base cursor.small le).guard,after.region,size⟩,kept⟩

theorem childStep (h : ChildReady b s child word i origin) (more : residue b ≠ 0) (hi : i < childSlots b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (childLeft b i))
      iprop(s.own cpu ∗ block child 4096 (childPages b word i)) continuedRows
      (Loop.targetPC (childLeft b (i+1))) iprop(∃ z : State,
        ⌜ChildReady b z child word (i+1) origin ∧ savedBounds z = savedBounds s⌝ ∗
        z.own cpu ∗ block child 4096 (childPages b word (i+1))) := by
  obtain ⟨y,v,path,call⟩ := visitChild (rsw := rsw) cpu hc image p cov ram h more hi
  have store := Install.Insert.run (rsw := rsw) cpu hc image p cov ram call.pre (childPages b word i)
  refine Replay.Program.embedTransition ?_ (fun _ hit => included hit)
  refine (path.append store).bind (own := fun t : State =>
    iprop(t.own cpu ∗ block child 4096 (childPages b word (i+1)))) ?_
  intro t out
  obtain ⟨z,done,ready⟩ := childFinish (rsw := rsw) cpu hc image p cov more hi call out
  apply (done.frame _).consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact ready

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
