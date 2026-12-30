import M0.Runtime.Kspace.Pool.Transfer.Global.Prepare

/-! Complete the callee's success or failure epilogue. The stack
and register result do not depend on the identity of the caller. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (block current granted)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m : Model} {s u v w t : State} {d req : Nat} {split : Bool}

theorem miss (h : Ready b m d req s) (p : Plan b) (none : ¬granted m req)
    (scan : Selected s u d req (selected m req)) :
    ∃ t, Early.run (exitSearch (selected m req)) u (GlobalReturn.sites false) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post b m d req s t := by
  obtain ⟨t,path,regs,tag,mem⟩ := scan.miss h.toInput
  rw [exitSearch,Search.exitPC,ite_eq_right (show ¬selected m req < 32 from none)]
  refine ⟨t,path,regs,mem.symm ▸ scan.effect,tag.trans (ite_eq_right none).symm,
    fun ok => (none ok).elim,?_,fun ok => (none ok).elim,fun ok => (none ok).elim,?_,?_,?_⟩
  · rw [mem,Serve.current,ite_eq_right none]
    exact stackBuckets p h.lists scan.writes
  · intro q len x old ok
    rw [mem]; exact early scan.writes old ok.1
  · intro y frame _ _
    rw [mem]
    intro j x word idx
    exact Lists.Copy.via p frame scan.writes (by decide +kernel) word idx
  intro y q len x frame _ word lo _
  rw [mem]
  exact early scan.writes word (Nat.le_trans (by decide +kernel)
    (Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo))

theorem returned (h : Ready b m d req s) (p : Plan b) (hit : granted m req)
    (prepared : Prepared b m d req (selected m req) (block m req) s u v split)
    (done : Finish.Post b v w req (block m req) (ptr d)
      (Success.pending m req (selected m req) (block m req)).amount)
    (back : GlobalReturn.Post true w s.regs t) : Post b m d req s t := by
  have edit := prepared.effect.trans (Success.finishEffect p prepared.args done)
  have gp := done.gp.trans (prepared.gp.trans prepared.scan.gp)
  have old := member h.small hit
  have lists := h.lists.bucket _ hit
  obtain ⟨_,_,node⟩ := lists.chain.get old
  have unlinked := done.descriptor p prepared.args prepared.interior.frame prepared.tag
    (by decide) (.inr (by decide))
  have effect := h.caller prepared.scan edit
  refine ⟨restored back gp,back.mem.symm ▸ effect,back.a0.trans (ite_eq_left hit).symm,
    fun _ => back.a1.trans done.address,?_,?_,?_,?_,?_,?_⟩
  · rw [back.mem,Serve.current,ite_eq_left hit]
    exact Success.debitBuckets p prepared.args done prepared.stored prepared.tag
  · intro _
    rw [back.mem]
    exact Success.interior p prepared.args done prepared.interior
  · intro _
    rw [back.mem]
    exact Insertion.Released.ofHead node effect.toShape done.unused unlinked
  · intro q len x word shared
    rw [back.mem]
    exact edit.keep (early prepared.scan.writes word shared.1) (h.layout.above shared)
  · intro y frame outside guard
    rw [back.mem]
    rw [Serve.current,ite_eq_left hit] at guard
    have diff : block m req ≠ y := fun eq => outside _ hit (eq ▸ old)
    intro j x word idx
    exact done.unaffected p prepared.args frame diff (prepared.keep p frame outside guard word idx) idx
  rw [back.mem]
  exact Success.finishOutside p Detach.globalTable hit old prepared.interior.frame
    h.layout.drop prepared.protect done

theorem pop (h : Ready b m d req s) (p : Plan b) (hit : granted m req)
    (prepared : Prepared b m d req (selected m req) (block m req) s u v split)
    (done : Finish.Post b v w req (block m req) (ptr d)
      (Success.pending m req (selected m req) (block m req)).amount) :
    ∃ t, Early.run Finish.exitPC w (GlobalReturn.sites true) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post b m d req s t := by
  have edit := prepared.effect.trans (Success.finishEffect p prepared.args done)
  have saved := h.saved prepared.scan edit
  obtain ⟨t,path,back⟩ := GlobalReturn.runAt true saved done.spAt h.base.symm rfl
  exact ⟨t,path,returned h p hit prepared done back⟩

end M0.Runtime.Kspace.Pool.Transfer.Global
