import M0.Runtime.Kspace.Table.DirectMap.Drop.Take

/-! The tail call restores the incoming link and stack pointer before
passing the original descriptor and range to dfs_release_lock. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}


variable {g : Pack.Guard} {lo hi : PAddr}

def shifted (t : State) (d : Nat) (a : PAddr) (g : Pack.Guard) (lo hi : PAddr) :=
  (prepared t d a g lo hi).set 11 (Cursor.Lock.alignedMaskAt g.level)

def result (s t : State) (d : Nat) (a : PAddr) (g : Pack.Guard) (lo hi : PAddr) :=
  let u := (shifted t d a g lo hi).set 11 (Cursor.Lock.alignedMaskAt g.level &&& lo)
  (((u.set 10 (Slot.va a 0)).set 1 (s.regs.get 1)).set 2 (Stack.addr d)).set 6
    (PcRel.upper tailPC exitPC)

theorem Primed.memTaken (p : Primed s t d g) : taken t.mem d g = finalMem s d g := by
  rw [p.mem]; rfl

theorem restoreRun (h : ReadyAt s d a g lo hi) (p : Primed s t d g) :
    Early.run restorePC (shifted t d a g lo hi) restore imageBank =
      some (exitPC,result s t d a g lo hi) := by
  have savedAt : t.regs.get 2 + 8 = saved d := by rw [p.stack,saved,BitVec.add_assoc]; rfl
  have back : t.regs.get 2 + 16 = Stack.addr d := by
    rw [p.stack,BitVec.add_assoc,show (-16 : PAddr) + 16 = 0#64 by decide,BitVec.add_zero]
  have link := h.savedLink
  rw [← p.memTaken] at link
  apply Instruction.link (ops := rv_ops% restore) (by kernel_rfl)
  erw [Segment.mask (Cursor.Lock.alignedMaskAt g.level &&& lo) (by rfl),
    PadIntegral.move (Slot.va a 0),PadIntegral.load (op := .ld) (x := s.regs.get 1)
      link (by exact savedAt),PadIntegral.adjust (Stack.addr d) (by exact back),
    PadIntegral.core 6 (PcRel.upper tailPC exitPC)]
  kernel_rfl

theorem post (h : ReadyAt s d a g lo hi) (p : Primed s t d g) :
    PostAt s (result s t d a g lo hi) d a g lo hi (s.regs.get 1) := by
  have mem : (result s t d a g lo hi).mem = finalMem s d g := p.memTaken
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem]; exact h.emptyTags
  · rw [mem]; exact h.range 105 h.view.current
  · rw [mem]; exact fun ok => h.stackEdits.has (h.space ok)
  · intro k other
    rw [← p.keeps k other]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    obtain ⟨a,b,c,e,f,l,o,i,j⟩ := other
    simp only [result,shifted,prepared,boundsLoaded,sized,loaded,State.set,RegMap.get,RegMap.set,
      ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right l,
      ite_eq_right o,ite_eq_right i,ite_eq_right j]
  · rw [mem]; exact h.stackEdits
  · rw [mem]; exact ⟨_,spillWrites s d,tagEdits h.room s g⟩
  · rw [mem]; exact fun empty => ⟨_,spillWrites s d,h.exactEdits empty⟩

def incoming (s : State) (d : Nat) (tmp ra : PAddr) :=
  ((s.set 10 (base d)).set 1 tmp).set 1 ra

theorem ReadyAt.enter (h : ReadyAt s d a g lo hi) (tmp ra : PAddr) :
    ReadyAt (incoming s d tmp ra) d a g lo hi :=
  ⟨h.room,h.depth,h.space,h.stack,h.view⟩

theorem PostAt.call {tmp : PAddr} (h : PostAt (incoming s d tmp ra) t d a g lo hi ra) :
    PostAt s t d a g lo hi ra := by
  refine ⟨h.stack,h.link,h.descriptor,h.subtree,h.beginAt,h.stop,h.empty,h.current,h.space,
    ?_,h.writes,h.edits,h.exactEdits⟩
  intro k hk
  rw [h.keeps k hk]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [incoming,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2.2.2.1]

theorem View.ofObject {source va : PAddr}
    (obj : Cursor.New.Return.ObjectAt m a d source lo hi g (base d) va) :
    View m d a g lo hi := by
  refine ⟨?_,?_,?_,?_,obj.position,obj.stop,obj.current⟩
  · have old := obj.tags _ g.bound
    rw [Pack.Guard.tag,ite_eq_left rfl] at old
    exact old
  · rw [tag,BitVec.add_assoc]
    have old := obj.guard
    rw [BitVec.ofNat_add] at old
    exact old
  · intro i bound
    exact ⟨_,obj.tags i (Nat.lt_trans bound g.bound)⟩
  intro i greater bound
  have old := obj.tags i bound
  rw [Pack.Guard.tag,ite_eq_right (show i ≠ g.index by omega)] at old
  exact old

theorem Ready.toAt (h : Ready s d a limit) :
    ReadyAt s d a (Pack.directGuard limit) (direct 0) (direct limit) := by
  obtain ⟨_,obj⟩ := h.object
  exact ⟨h.room,h.depth,h.space,h.stack,View.ofObject obj⟩

theorem PostAt.args
    (h : PostAt s t d a (Pack.directGuard limit) (direct 0) (direct limit) ra) :
    Args t d a limit ra :=
  ⟨h.stack,h.link,h.descriptor,h.subtree.trans (Cursor.Lock.legalShift limit).2,
    h.beginAt,h.stop,h.empty,h.space⟩

theorem Post.ofAt (h : Ready s d a limit)
    (out : PostAt s t d a (Pack.directGuard limit) (direct 0) (direct limit) ra) :
    Post s t d a limit ra := by
  refine ⟨out.args,out.keeps,out.writes,out.exactEdits ?_⟩
  obtain ⟨_,obj⟩ := h.object
  intro i bound
  have old := obj.tags i (Nat.lt_trans bound (Pack.directGuard limit).bound)
  rw [Pack.Guard.tag,ite_eq_right (Nat.ne_of_lt bound)] at old
  exact old

end M0.Runtime.Kspace.Table.DirectMap.Drop
