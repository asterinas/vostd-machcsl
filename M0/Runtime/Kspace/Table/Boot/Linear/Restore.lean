import M0.Runtime.Kspace.Table.Boot.Linear.Publish
import M0.Runtime.Kspace.Table.AllocEntry.Return

/-! Recover the caller of alloc_if_none after installing a new child.
The nine spills belong to the caller that built the indirect entry,
independently of the later allocation, encoding and publication. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

structure CallbackReturnAt (c z : State) (child : PAddr) (d : Nat) (arg : PAddr) : Prop where
  ready : AllocEntry.Restorable c.regs z d
  tag : z.regs.get 9 = 1
  value : z.regs.get 18 = Slot.va child 0
  keepAt : ∀ {q : PAddr} {k : Nat} {val : BitVec (8*k)}, Report.Word c.mem q k val →
    (physical (AllocEntry.top d)).toNat ≤ q.toNat → q.toNat+k ≤ initStackPA.toNat + initStackSize →
    apart (physical (arg+8)) 8 q k →
    Report.Word z.mem q k val
  space : Walk.StackSpace z.mem

theorem callbackReturnAt {d : Nat} {c : State} {root arg child ref old : PAddr} {xs : List PAddr}
    {l : BitVec 8} {n : BitVec 16} (p : Plan b) (site : CallbackSite d arg)
    (sp : c.regs.get 2 = AllocEntry.top d)
    (space : Walk.StackSpace c.mem)
    (served : Served b (dispatchedAt img c d root arg ref l) v d xs child old l)
    (packed : AllocEntry.Success.Packed b v t child d l)
    (parent : Slot.Frame b root) (diff : child ≠ root)
    (out : AllocEntry.Install.PostAt b t z root arg ref (Encode.encoded child 0) n) :
    CallbackReturnAt c z child d arg := by
  have prior := callbackKeepAt p site.lower served packed parent diff
  have was : AllocEntry.Saved c.regs d (dispatchedAt img c d root arg ref l).mem :=
    site.room.saved space
  have upper : AllocEntry.Upper c.regs (dispatchedAt img c d root arg ref l).regs := by
    intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl <;> rfl
  have saved := prior.saved site.room was
  obtain ⟨_,fresh,enc⟩ := packed.trace
  obtain ⟨_,_,_,locked,_⟩ := fresh.trace
  have stack := (out.keep 2 (by decide)).trans ((packed.keeps 2 (by decide)).trans served.input.stack)
  have tag := (out.keep 9 (by decide)).trans ((enc.keeps 9 (by decide)).trans locked.one)
  have value := (out.keep 18 (by decide)).trans enc.descriptor
  obtain ⟨_,copy,inc⟩ := out.writes
  have first := site.layout.first
  have base := site.start
  have last := AllocEntry.Success.stackBound site.room
  refine ⟨⟨sp,stack,?_,?_⟩,tag,value,?_,?_⟩
  · intro j hj
    obtain ⟨_,hi⟩ := AllocEntry.Success.spillBounds site.room hj
    refine ⟨(saved j hj).1,inc.keep (copy.keep (saved j hj).2 (.inr ?_)) (.inr ?_)⟩
    · omega
    exact Nat.le_trans hi (Nat.le_trans (by omega : (physical (AllocEntry.top d)).toNat ≤ initStackPA.toNat + initStackSize)
      (Nat.le_trans (by decide +kernel) (parent.afterDataAt p 0 (by decide))))
  · intro k hk
    have safe : ∀ j ∈ ([3,24,25,26,27] : List (BitVec 5)),
        j ∉ [10,11,12] ∧ j ∈ [2,3,8,20,24,25,26,27] ∧
        j ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
    obtain ⟨pub,pack,cache⟩ := safe k hk
    exact (out.keep k pub).trans
      ((packed.keeps k pack).trans ((served.post.kept k cache).trans (upper k hk)))
  · intro loc width val old lo hi separate
    have above := site.room.pastSpills
    have pushed := (site.room.writes c).keep old (.inl (by omega))
    have held := prior.keep pushed (.inl ⟨by omega,hi⟩)
    exact inc.keep (copy.keep held separate)
      (.inr (Nat.le_trans hi (Nat.le_trans (by decide +kernel) (parent.afterDataAt p 0 (by decide)))))
  exact fun hit => inc.has (copy.has (prior.has ((site.room.writes c).has (space hit))))

abbrev CallbackReturn (c z : State) (child : PAddr) :=
  CallbackReturnAt c z child callDepth entrySP

theorem CallbackReturn.keep {c z : State} {child q : PAddr} {k : Nat} {val : BitVec (8*k)}
    (h : CallbackReturn c z child) (old : Report.Word c.mem q k val)
    (lo : (physical entrySP).toNat + 24 ≤ q.toNat)
    (hi : q.toNat+k ≤ initStackPA.toNat + initStackSize) : Report.Word z.mem q k val :=
  h.keepAt old (Nat.le_trans (by decide +kernel) lo) hi (.inl (Nat.le_trans (by decide +kernel) lo))

theorem callbackReturn {c : State} {root child ref old : PAddr} {xs : List PAddr}
    {l : BitVec 8} {n : BitVec 16} (p : Plan b) (sp : c.regs.get 2 = entrySP)
    (space : Walk.StackSpace c.mem)
    (served : Served b (dispatched img c root ref l) v callDepth xs child old l)
    (packed : AllocEntry.Success.Packed b v t child callDepth l)
    (parent : Slot.Frame b root) (diff : child ≠ root)
    (out : AllocEntry.Install.PostAt b t z root entrySP ref (Encode.encoded child 0) n) :
    CallbackReturn c z child :=
  callbackReturnAt p directSite sp space served packed parent diff out

/-- The saved caller is the state that actually built the vacant entry.
The guard array resides above all temporary allocation and entry writes. -/
structure CallFrame (b : BootConfig) (u z : State) (a child : PAddr) : Prop where
  caller : ∃ q c, Down.Post u q (a+4096) cursorDepth b.limit (count b) ∧
    Vacancy.Post q c entrySP (Check.guardVA b.limit cursorDepth) (count b) 0 ∧
    AllocEntry.Restorable c.regs z callDepth
  tag : z.regs.get 9 = 1
  value : z.regs.get 18 = Slot.va child 0
  keep : ∀ {q : PAddr} {k : Nat} {val : BitVec (8*k)}, Report.Word u.mem q k val →
    (physical entrySP).toNat + 24 ≤ q.toNat → q.toNat+k ≤ initStackPA.toNat + initStackSize →
    Report.Word z.mem q k val
  space : Walk.StackSpace z.mem

theorem Encoded.callFrame (h : Encoded img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (out : AllocEntry.Install.PostAt b t z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))) : CallFrame b u z a (newPage b r a) := by
  obtain ⟨_,ret,packed⟩ := h.trace
  obtain ⟨_,_,call,eq,_,_,served⟩ := ret.pick
  have root := call.live.held.frame
  obtain ⟨_,req,rfl⟩ := call.trace
  obtain ⟨q,c,down,vacant,layout,rfl⟩ := req.trace
  have done := callbackReturn (img := img) (c := c) (ref := parentRef b) p vacant.stack
    layout.space served packed root (entry.distinct small eq).1 out
  refine ⟨⟨q,c,down,vacant,done.ready⟩,done.tag,done.value,?_,done.space⟩
  intro loc width val old lo hi
  rw [← down.mem] at old
  exact done.keep (vacant.writes.keep old (.inl lo)) lo hi

theorem Encoded.restore (h : Encoded img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (out : AllocEntry.Install.PostAt b t z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))) :
    ∃ caller, AllocEntry.Restorable caller z callDepth ∧ caller.get 1 = Vacancy.resumePC ∧
      caller.get 2 = entrySP ∧ caller.get 3 = KA.cpuLocal ∧ z.regs.get 9 = 1 ∧
      z.regs.get 18 = Slot.va (newPage b r a) 0 := by
  have frame := h.callFrame p entry small out
  obtain ⟨_,_,down,vacant,ready⟩ := frame.caller
  exact ⟨_,ready,vacant.ra,vacant.stack,
    (vacant.keeps 3 (by decide)).trans ((down.keeps 3 (by decide)).trans entry.gp),
    frame.tag,frame.value⟩

structure Back (z w : State) (child : PAddr) : Prop where
  tag : w.regs.get 10 = 1
  value : w.regs.get 11 = Slot.va child 0
  stack : w.regs.get 2 = entrySP
  gp : w.regs.get 3 = KA.cpuLocal
  mem : w.mem = z.mem
  ra : w.regs.get 1 = Vacancy.resumePC
  restored : ∃ caller, AllocEntry.Restorable caller z callDepth ∧ AllocEntry.Restored caller w.regs

/-- SP is fixed by the frame, the upper registers are unchanged,
and each of the nine saved registers has a unique spill word. -/
theorem Back.caller {w : State} {child : PAddr} {caller : RegMap} (h : Back z w child)
    (ready : AllocEntry.Restorable caller z callDepth) : AllocEntry.Restored caller w.regs := by
  obtain ⟨other,ok,regs⟩ := h.restored
  have source : ∀ j ∈ ([1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)),
      j = 2 ∨ j ∈ [3,24,25,26,27] ∨ j ∈ AllocEntry.slots.map Prod.fst := by decide +kernel
  intro k hit
  rw [regs k hit]
  rcases source k hit with rfl|upper|saved
  · exact ok.top.trans ready.top.symm
  · exact (ok.upper k upper).symm.trans (ready.upper k upper)
  obtain ⟨slot,mem,rfl⟩ := List.mem_map.mp saved
  have left := (ok.saved slot mem).2
  have right := (ready.saved slot mem).2
  exact (Prod.mk.inj (Option.some.inj (left.symm.trans right))).1

theorem Back.run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {caller : RegMap} {child : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (ready : AllocEntry.Restorable caller z callDepth)
    (ra : caller.get 1 = Vacancy.resumePC) (gp : caller.get 3 = KA.cpuLocal)
    (tag : z.regs.get 9 = 1) (value : z.regs.get 18 = Slot.va child 0) :
    ∃ w, Binary.path phys K cpu cfg AllocEntry.leavePC (z.own cpu) AllocEntry.leaveRows
      Vacancy.resumePC (w.own cpu) ∧ Back z w child := by
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (AllocEntry.leaveRun ready)
  have pc : jumpPc (caller.get 1) = Vacancy.resumePC := by rw [ra]; decide +kernel
  rw [pc] at path
  have regs := AllocEntry.restored ready
  exact ⟨_,path,tag,value,(regs 2 (by decide)).trans ready.top,(regs 3 (by decide)).trans gp,rfl,
    (regs 1 (by decide)).trans ra,caller,ready,regs⟩

theorem Encoded.back [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (h : Encoded img b s u t r a word) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (out : AllocEntry.Install.PostAt b t z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))) :
    ∃ w, Binary.path phys K cpu cfg AllocEntry.leavePC (z.own cpu) AllocEntry.leaveRows
      Vacancy.resumePC (w.own cpu) ∧ Back z w (newPage b r a) := by
  obtain ⟨caller,ready,ra,_,gp,tag,value⟩ := h.restore p entry small out
  exact Back.run cpu hc image access ready ra gp tag value

end M0.Runtime.Kspace.Table.Boot.Linear
