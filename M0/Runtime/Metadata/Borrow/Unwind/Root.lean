import M0.Runtime.Metadata.Borrow.Unwind.Link

/-! The second conversion marks root slot 511. The caller supplies
the actual store transition separately. At slot 511 the cursor increment
exits directly, without a further PTE load. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 850000

structure RootCall (s q w : State) : Prop where
  conversion : ∃ z, Update.Post q z ∧ Encode.Result z w KA.bootL3 0x40
  cursor : w.regs.get 19 = Walk.cursorAt KA.rootPageTable 511
  value : w.regs.get 10 = Dive.Cell.root.word ||| 0x100
  address : Skip.address w = pteAddr KA.rootPPN 511
  limit : w.regs.get 20 = Walk.cursorAt KA.rootPageTable 512
  space : Walk.StackSpace w.mem
  stack : w.regs.get 2 = childSP
  finish : Finish.Ready s.regs w
  ra : s.regs.get 1 = Root.returnPC

structure Complete (s w x : State) : Prop where
  finish : Finish.Post s.regs (last w) x
  mem : x.mem = w.mem
  space : Walk.StackSpace x.mem
  stack : x.regs.get 2 = s.regs.get 2
  sp : x.regs.get 2 = rootSP
  ret : x.regs.get 1 = Root.returnPC
  saved : ∀ item ∈ Walk.callee, x.regs.get item.1 = s.regs.get item.1

variable {r s t q z w x : State}

private theorem restoredLimit {p u : State}
    (entry : u = Dive.enter (Dive.tested p Dive.Cell.root.word))
    (done : Finish.Post u.regs (atExit t) q) : q.regs.get 20 = p.regs.get 20 := by
  subst u
  exact done.saved (20,48) (by decide +kernel)

theorem Post.limit (h : Post s t q) (root : Root.Post r s) :
    q.regs.get 20 = Walk.cursorAt KA.rootPageTable 512 := by
  obtain ⟨u,ready,done⟩ := h.trace
  obtain ⟨a,walk,call⟩ := ready.parent
  rw [restoredLimit call.state done,Skip.keepHigh,walk.endPage,Walk.start,root.root]
  decide +kernel

private theorem restoreRoot (before : Finish.Ready s.regs z)
    (ptr : z.regs.get 2 = childSP) (enc : Encode.Result z w KA.bootL3 0x40) :
    Finish.Ready s.regs w := by
  have sep : Walk.callee.all (fun i => decide (apart (Encode.slot z.regs) 16
      (physical (z.regs.get 2 + i.2.signExtend 64)) 8)) = true := by
    rw [Encode.slot,Encode.localSP,ptr]
    decide +kernel
  refine ⟨enc.stack.trans before.sp,?_⟩
  intro i hi
  rw [enc.stack]
  have old := before.saved i hi
  exact ⟨old.1,enc.writes.keep old.2 (of_decide_eq_true (List.all_eq_true.mp sep i hi))⟩

theorem rootCall (root : Root.Post r s) (h : Post s t q) :
    ∃ w, Early.run Dive.returnPC q (Update.sites ++ Encode.sites) imageBank =
      some (Update.returnPC,w) ∧ RootCall s q w := by
  obtain ⟨z,pack,upd⟩ := Update.run (Update.readyAt h.space h.stack)
  obtain ⟨tag,attrs,page⟩ := upd.fields h.tag h.flags h.child
  have stack : Walk.StackSpace z.mem := fun hit => upd.writes.has (h.space hit)
  have ptr := upd.stack.trans h.stack
  obtain ⟨w,encode,enc⟩ := Encode.run (Encode.readyAt tag attrs page upd.ptr stack ptr)
  have ra : jumpPc (z.regs.get 1) = Update.returnPC := by rw [upd.ret]; decide +kernel
  rw [ra] at encode
  have pos : w.regs.get 19 = Walk.cursorAt KA.rootPageTable 511 := by
    rw [enc.keep 19 (by decide) (by decide) (by decide),upd.regs]
    exact h.cursor
  refine ⟨w,Early.run_chain pack encode,⟨z,upd,enc⟩,pos,?_,?_,?_,
    fun hit => enc.writes.has (stack hit),enc.stack.trans ptr,
    restoreRoot (upd.saved h.rootReady) ptr enc,root.ret⟩
  · rw [enc.out]
    decide +kernel
  · rw [Skip.address,pos]
    decide +kernel
  rw [enc.keep 20 (by decide) (by decide) (by decide),upd.regs]
  exact h.limit root

theorem RootCall.advance (call : RootCall s q w) :
    Early.run jumpPC w edgeSites imageBank = some (Skip.exitPC,last w) :=
  increment w true (by rw [call.cursor,call.limit]; decide +kernel)

theorem RootCall.ready (call : RootCall s q w) : Finish.Ready s.regs (last w) := by
  have ptr : (last w).regs.get 2 = w.regs.get 2 := rfl
  refine ⟨ptr.trans call.finish.sp,?_⟩
  rw [ptr]
  exact call.finish.saved

theorem RootCall.top (call : RootCall s q w) : s.regs.get 2 = rootSP :=
  recoverSP (call.finish.sp.symm.trans call.stack)

theorem RootCall.complete (call : RootCall s q w) (done : Finish.Post s.regs (last w) x) :
    Complete s w x := by
  have mem : x.mem = w.mem := done.mem
  refine ⟨done,mem,?_,done.stack,done.stack.trans call.top,?_,done.saved⟩
  · rw [mem]
    exact call.space
  exact (done.saved (1,88) (by decide +kernel)).trans call.ra

theorem exitRoot (call : RootCall s q w) :
    ∃ x, Early.run jumpPC w (edgeSites ++ Finish.sites) imageBank =
      some (Root.returnPC,x) ∧ Complete s w x := by
  obtain ⟨x,finish,done⟩ := Finish.run call.ready
  have target : jumpPc (s.regs.get 1) = Root.returnPC := by rw [call.ra]; decide +kernel
  rw [target] at finish
  exact ⟨x,Early.run_chain call.advance finish,call.complete done⟩

end M0.Runtime.Metadata.Borrow.Unwind
