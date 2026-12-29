import M0.Runtime.Metadata.Borrow.Writeback.Spec

/-! The first borrow traverses both pre-existing page-table pointers.
Each recursive call, slot scan, conversion and return preserves gp. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {s t x : State}

private theorem restoreGP {r : RegMap} (done : Finish.Post r s t) :
    t.regs.get 3 = s.regs.get 3 := by rw [done.regs]; rfl

private theorem diveGP {slot : Dive.Cell} {page depth : PAddr} {before : State}
    (call : Dive.Descent slot page depth before s t) :
    t.regs.get 3 = before.regs.get 3 := by rw [call.state]; rfl

private theorem advanceGP (h : Traversal.AtStore s t) :
    t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨z,entered,enc⟩ := h
  obtain ⟨p,u,v,y,w,out,root,call,parent,second,frame,done,upd⟩ := entered.trace
  have a : t.regs.get 3 = out.regs.get 3 := by
    rw [enc.keep 3 (by decide) (by decide) (by decide),upd.regs]; rfl
  have b : out.regs.get 3 = y.regs.get 3 := by
    rw [restoreGP done,Skip.advanceKeeps,Walk.keepLast,frame.regs]; rfl
  have c : y.regs.get 3 = u.regs.get 3 := by
    rw [diveGP second,Walk.atPointer,Skip.keeps,parent.regs]; rfl
  have d : u.regs.get 3 = s.regs.get 3 := by
    rw [diveGP call,Skip.keepHigh,root.regs]; rfl
  exact a.trans (b.trans (c.trans d))

theorem Writeback.Post.gp (back : Writeback.Post s x) : x.regs.get 3 = s.regs.get 3 := by
  obtain ⟨t,q,w,store,unwind,call,done⟩ := back.trace
  obtain ⟨_,_,returned⟩ := unwind.trace
  obtain ⟨z,upd,enc⟩ := call.conversion
  have last : x.regs.get 3 = w.regs.get 3 := by rw [restoreGP done.finish]; rfl
  have convert : w.regs.get 3 = q.regs.get 3 := by
    rw [enc.keep 3 (by decide) (by decide) (by decide),upd.regs]; rfl
  have ret : q.regs.get 3 = t.regs.get 3 := by rw [restoreGP returned]; rfl
  exact last.trans (convert.trans (ret.trans (advanceGP store)))

end M0.Runtime.Metadata.Borrow
