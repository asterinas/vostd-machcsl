import M0.Runtime.Metadata.Borrow.Unwind.Frames

/-! Reconstruct the L3 exit solely from the execution recorded at
the store. The only new word used by the loop is L3 slot 511, supplied separately to the ordinary load. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 650000

variable {a s t u v y z out q : State}

/-- Reading the non-leaf pointer and returning from its child preserve
the bound, the valid-bit mask, and the next level in the parent. -/
private theorem carry {p x : State} {cell : Dive.Cell}
    (entry : y = Dive.enter (Dive.tested p cell.word))
    (done : Finish.Post y.regs x out) (update : Update.Post out z) (encode : Encode.Post z t) :
    t.regs.get 20 = p.regs.get 20 ∧ t.regs.get 21 = p.regs.get 21 := by
  subst y
  refine ⟨(encode.keep 20 (by decide) (by decide) (by decide)).trans ?_,
    (encode.keep 21 (by decide) (by decide) (by decide)).trans ?_⟩
  · rw [update.regs]
    exact done.saved (20,48) (by decide +kernel)
  rw [update.regs]
  exact done.saved (21,40) (by decide +kernel)

theorem fromStore (h : Traversal.AtStore s t) : ∃ u, Ready s t u := by
  obtain ⟨z,atCall,enc⟩ := h
  obtain ⟨a,u,v,y,w,out,root,call,parent,second,frame,done,upd⟩ := atCall.trace
  obtain ⟨ptr,slots,finish⟩ := frames root call parent second frame done upd enc atCall.sp
  obtain ⟨limit,mask⟩ := carry second.state done upd enc
  have boundary := limit.trans (Walk.childCursor call parent).2.1
  have one : t.regs.get 21 = 1 := by
    rw [mask,Walk.atPointer,Skip.keeps,parent.regs]
    rfl
  obtain ⟨step,check,addr⟩ := toLast enc.cursor boundary one
  exact ⟨u,⟨a,root,call⟩,step,check,addr,finish,by rw [call.ret]; decide +kernel,
    ptr,enc.space,slots⟩

theorem returned (h : Ready s t u) (done : Finish.Post u.regs (atExit t) q) :
    Post s t q := by
  obtain ⟨a,root,call⟩ := h.parent
  obtain ⟨depth,tag,flags,page⟩ := Update.restored call.state done
  have stack : q.regs.get 2 = s.regs.get 2 + (-96) := by
    rw [done.stack,call.stack,root.regs]
    rfl
  have mem : q.mem = t.mem := done.mem
  have space : Walk.StackSpace t.mem := h.space
  have slots := h.rootSlots
  rw [← mem] at space slots
  refine ⟨⟨u,h,done⟩,mem,space,done.stack.trans h.ptr,
    (done.saved (1,88) (by decide +kernel)).trans call.ret,
    (done.saved (19,56) (by decide +kernel)).trans call.cursor,
    Slots.ready slots stack,page.trans call.root,?_,flags,?_⟩
  · rw [tag,Skip.keepHigh,root.regs]
    rfl
  rw [depth,Skip.keepHigh,root.regs]
  rfl

theorem skipLast (h : Ready s t u) :
    Early.run Walk.loadPC (Skip.withEntry (KA.bootL3+0xff8) 0 (last t)) Skip.sites imageBank =
      some (Skip.exitPC,Skip.withEntry (KA.bootL3+0xff8) 0 (atExit t)) := by
  have run := Skip.run h.check
  rw [h.addr] at run
  exact run

theorem run (h : Ready s t u) :
    ∃ q, Early.run Skip.exitPC (atExit t) Finish.sites imageBank =
      some (Dive.returnPC,q) ∧ Post s t q := by
  obtain ⟨q,exec,done⟩ := Finish.run h.finish
  rw [h.target] at exec
  exact ⟨q,exec,returned h done⟩

end M0.Runtime.Metadata.Borrow.Unwind
