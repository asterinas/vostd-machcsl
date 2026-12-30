import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildSpec

/-! Both the first and subsequent 4 KiB writes restore the same
mapper frame. Advance the cursor and either return at the end of
the mapping or issue the next physical request. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {child : PAddr} {i : Nat} {origin : Memory}

structure ChildCall (b : BootConfig) (s y v : State) (child word : PAddr) (i : Nat)
    (origin : Memory) : Prop where
  issued : ∃ u, Invoke.Next.Ready u cursorDepth (childPos b i) (direct (childPos b i))
      (childLeft b i) .base ∧
    Invoke.Next.Post u s cursorDepth (childPos b i) (direct (childPos b i)) (childLeft b i) .base
  cursor : ChildCursor b y.mem child (childPos b i)
  saved : DirectMap.Enter.Saved cursorDepth s.regs y.mem
  gp : y.regs.get 3 = KA.cpuLocal
  branch : ∃ w, SlotBranch w y
  visit : SlotVisit y v .base (childPos b i) i
  pre : Install.Insert.Ready b v child .base (childPos b i) word i (BitVec.ofNat 16 i)
  keeps : ChildKeeps b child origin y.mem

theorem childZero (b : BootConfig) :
    childPos b 0 = pos b (slots b) ∧ childLeft b 0 = left b (slots b) := by
  simp [childPos,childLeft]

theorem ChildWritten.call (h : ChildWritten img b s t r a word) (p : Plan b)
    (base : Cursor.Range b.limit) (state : Ready img b s r a word (slots b)) (more : residue b ≠ 0) :
    ∃ y v, ResumedChild img b s y r a word ∧ ChildCall b s y v (nestedPage b r a) word 0 y.mem ∧
      Install.Insert.Post b v t (nestedPage b r a) .base (childPos b 0) word 0 (BitVec.ofNat 16 0) := by
  obtain ⟨y,v,start,visit,pre,out⟩ := h.trace
  obtain ⟨_,_,_,saved,gp⟩ := start.facts p
  obtain ⟨_,_,w,_,_,_,call⟩ := start.trace
  have ne : left b (slots b) ≠ 0 := by
    intro eq
    have size := (endFacts base).1
    rw [eq] at size
    exact more size.symm
  refine ⟨y,v,start,⟨?_,?_,saved,gp,⟨w,call⟩,?_,?_,ChildKeeps.refl ..⟩,?_⟩
  · rw [(childZero b).1,(childZero b).2]
    exact state.sent ne ((endFacts base).2 ne).2
  · rw [(childZero b).1]; exact start.cursor
  · rw [(childZero b).1]; exact visit
  · rw [(childZero b).1]; exact pre
  rw [(childZero b).1]; exact out

structure ChildReturned (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  written : ∃ t, ChildWritten img b s t r a word
  saved : savedBounds z = savedBounds s
  ready : ∃ y, ResumedChild img b s y r a word ∧ ChildReady b z (nestedPage b r a) word 1 y.mem

theorem ChildCall.headers (call : ChildCall b s y v child word i origin)
    (p : Plan b) (out : Install.Insert.Post b v t child .base (childPos b i) word i (BitVec.ofNat 16 i))
    {q k val} (old : Report.Word origin q k val)
    (high : initStackPA.toNat + initStackSize ≤ q.toNat) (sep : apart (Slot.pa b child 0) 2 q k) :
    Report.Word t.mem q k val := by
  obtain ⟨_,_,before,node,after,_⟩ := out.edits p call.pre.vacant.request.frame
  have prior := PTE.Return.visitWrites cursorRoom (by decide +kernel) call.visit
  have start := prior.keep (call.keeps.headers old high sep) (.inl (Nat.le_trans (by decide +kernel) high))
  exact after.keep (node.keep (before.keep start (.inl high)) sep) (.inl high)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov

theorem childFinish (more : residue b ≠ 0) (hi : i < childSlots b)
    (call : ChildCall b s y v child word i origin)
    (out : Install.Insert.Post b v t child .base (childPos b i) word i (BitVec.ofNat 16 i)) :
    ∃ z : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg PTE.Write.exitPC
      (t.own cpu) (moveRows ++ DirectMap.Loop.rows) (Loop.targetPC (childLeft b (i+1))) (z.own cpu) ∧
      ChildReady b z child word (i+1) origin ∧ savedBounds z = savedBounds s := by
  have base := Cursor.Range.ofPlan p cov
  have access := Tree.access cpu hc b rsw
  have frame := call.pre.vacant.request.frame
  have cursor := call.cursor
  obtain ⟨_,branch⟩ := call.branch
  obtain ⟨_,request,sent⟩ := call.issued
  obtain ⟨u,ret,j,done,tail,ready,space⟩ := exitAt (src := s) cpu hc image access p frame
    call.saved sent.stack cursor.fields.level cursor.fields.current cursor.fields.start branch call.visit out
  have step : Forward.Inside.Ready u (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
      (direct (childPos b i)) .base .third :=
    ⟨ready,by decide +kernel,childInside base more hi⟩
  obtain ⟨w,path,moved⟩ := Forward.Inside.run cpu hc image access step
  rw [tail.ra.trans sent.ra,show jumpPc DirectMap.returnPC = DirectMap.returnPC by decide +kernel] at path
  obtain ⟨kept,room⟩ := insideFields (src := s) tail moved space
  have saved := boundsRestored kept
  have test := loopAfterPage kept room moved.stack request sent
  rw [← (childSucc b i).1,← (childSucc b i).2] at test
  obtain ⟨z,again,post⟩ := DirectMap.Loop.run cpu hc image access test (childRange base hi)
  have addr := moved.value
  rw [Install.advanceAlignedAt (childAligned base (Nat.le_of_lt hi)),← (childSucc b i).1] at addr
  obtain ⟨_,spill,update⟩ := moved.edits
  rw [tail.mem] at spill
  have copy : TailGuards.Preserved y.mem w.mem := by
    intro q k val old ok
    have saved := done.aboveAt p frame call.visit out old (Nat.le_trans (by decide +kernel) ok.1)
      (Nat.le_trans ok.2.1 (by decide +kernel))
    exact update.keep (spill.keep saved (.inl (Nat.le_trans (by decide +kernel) ok.1))) ok.2.2
  have live := cursor.update addr copy
  have kept : ChildKeeps b child origin w.mem := by
    refine ⟨fun old ok => copy (call.keeps.cursor old ok) ok,?_⟩
    intro q k val old hi sep
    have after := done.writes.keep (call.headers p out old hi sep) (.inl (Nat.le_trans (by decide +kernel) hi))
    exact update.keep (spill.keep after (.inl (Nat.le_trans (by decide +kernel) hi)))
      (.inl (Nat.le_trans (by decide +kernel) hi))
  have state := (((childDescriptor p call.pre out).keep p done.writes (by decide +kernel)).keep
    p spill (by decide +kernel)).keep p update (by decide +kernel)
  have gp := (moved.keeps 3 (by decide)).trans ((done.gp call.visit out tail).trans call.gp)
  exact ⟨z,(ret.append path).append again,ChildReady.again p live state gp ⟨moved.stack,room⟩ kept post,
    (Loop.post_saved post).trans saved⟩

theorem childReturn (state : Ready img b s r a word (slots b)) (h : ChildWritten img b s t r a word)
    (more : residue b ≠ 0) :
    ∃ z : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg PTE.Write.exitPC
      (t.own cpu) (moveRows ++ DirectMap.Loop.rows) (Loop.targetPC (childLeft b 1)) (z.own cpu) ∧
      ChildReturned img b s z r a word := by
  have base := Cursor.Range.ofPlan p cov
  obtain ⟨y,_,start,call,out⟩ := h.call p base state more
  obtain ⟨z,path,post⟩ := childFinish (rsw := rsw) cpu hc image p cov more (childPositive base more) call out
  exact ⟨z,path,⟨t,h⟩,post.2,y,start,post.1⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
