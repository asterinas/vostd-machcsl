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

private theorem callerFrame (h : Allocating img b s u v a word) :
    ∃ c : State, c.regs.get 1 = Vacancy.resumePC ∧ c.regs.get 2 = entrySP ∧
      c.regs.get 3 = u.regs.get 3 ∧ AllocEntry.Saved c.regs callDepth v.mem ∧
      AllocEntry.Upper c.regs v.regs := by
  obtain ⟨_,req,rfl⟩ := h.trace
  obtain ⟨_,c,down,vacant,layout,rfl⟩ := req.trace
  refine ⟨c,vacant.ra,vacant.stack,(vacant.keeps 3 (by decide)).trans (down.keeps 3 (by decide)),
    callRoom.saved layout.space,?_⟩
  intro k hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Encoded.restore (h : Encoded img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (out : AllocEntry.Install.PostAt b t z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))) :
    ∃ caller, AllocEntry.Restorable caller z callDepth ∧ caller.get 1 = Vacancy.resumePC ∧
      caller.get 2 = entrySP ∧ caller.get 3 = KA.cpuLocal ∧ z.regs.get 9 = 1 ∧
      z.regs.get 18 = Slot.va (newPage b r a) 0 := by
  obtain ⟨_,ret,packed⟩ := h.trace
  obtain ⟨_,_,call,eq,_,_,served⟩ := ret.pick
  obtain ⟨c,ra,sp,gp,was,upper⟩ := callerFrame call
  have root := call.live.held.frame
  have prior := (served.preserved p root cacheRoom.lower).trans
    (packed.preservedFromRequest p root served.input.frame (entry.distinct small eq).1
      callRoom (by decide +kernel))
  have saved := prior.saved callRoom was
  obtain ⟨_,fresh,enc⟩ := packed.trace
  obtain ⟨_,_,_,locked,_⟩ := fresh.trace
  have stack := (out.keep 2 (by decide)).trans ((packed.keeps 2 (by decide)).trans served.input.stack)
  have tag := (out.keep 9 (by decide)).trans ((enc.keeps 9 (by decide)).trans locked.one)
  have value := (out.keep 18 (by decide)).trans enc.descriptor
  refine ⟨c.regs,⟨sp,stack,?_,?_⟩,ra,sp,gp.trans entry.gp,tag,value⟩
  · obtain ⟨_,copy,inc⟩ := out.writes
    intro j hj
    obtain ⟨_,hi⟩ := AllocEntry.Success.spillBounds callRoom hj
    refine ⟨(saved j hj).1,inc.keep (copy.keep (saved j hj).2 (.inr ?_)) (.inr ?_)⟩
    · rw [entrySP,callRoom.frame.first]
      omega
    exact Nat.le_trans hi (Nat.le_trans (by decide +kernel) (root.afterDataAt p 0 (by decide)))
  intro k hk
  have safe : ∀ j ∈ ([3,24,25,26,27] : List (BitVec 5)),
      j ∉ [10,11,12] ∧ j ∈ [2,3,8,20,24,25,26,27] ∧
      j ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  obtain ⟨pub,pack,cache⟩ := safe k hk
  exact (out.keep k pub).trans
    ((packed.keeps k pack).trans ((served.post.kept k cache).trans (upper k hk)))

structure Back (z w : State) (child : PAddr) : Prop where
  tag : w.regs.get 10 = 1
  value : w.regs.get 11 = Slot.va child 0
  stack : w.regs.get 2 = entrySP
  gp : w.regs.get 3 = KA.cpuLocal
  mem : w.mem = z.mem
  ra : w.regs.get 1 = Vacancy.resumePC
  restored : ∃ caller, AllocEntry.Restorable caller z callDepth ∧ AllocEntry.Restored caller w.regs

theorem Encoded.back [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (h : Encoded img b s u t r a word) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (out : AllocEntry.Install.PostAt b t z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))) :
    ∃ w, Binary.path phys K cpu cfg AllocEntry.leavePC (z.own cpu) AllocEntry.leaveRows
      Vacancy.resumePC (w.own cpu) ∧ Back z w (newPage b r a) := by
  obtain ⟨caller,ready,ra,sp,gp,tag,value⟩ := h.restore p entry small out
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (AllocEntry.leaveRun ready)
  have pc : jumpPc (caller.get 1) = Vacancy.resumePC := by rw [ra]; decide +kernel
  rw [pc] at path
  have regs := AllocEntry.restored ready
  exact ⟨_,path,tag,value,(regs 2 (by decide)).trans sp,(regs 3 (by decide)).trans gp,rfl,
    (regs 1 (by decide)).trans ra,caller,ready,regs⟩

end M0.Runtime.Kspace.Table.Boot.Linear
