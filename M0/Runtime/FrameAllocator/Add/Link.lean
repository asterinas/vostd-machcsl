import M0.Runtime.Metadata.Callee.Restore
import M0.Runtime.FrameAllocator.Add.Proof
import M0.Runtime.FrameAllocator.Add.Counter
import M0.Runtime.FrameAllocator.Current.Link
import M0.Runtime.FrameAllocator.Release.Preserve

/-! Compose both SIE tests, the CPU-local load and the AMO on the live
mapping. Keep enough stack and register state for the alignment tests. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1550000

variable {s t : State} {lo hi bytes old status : PAddr}

theorem ready {fresh : Bool} {w v : State} {img : Image}
    (gp : w.regs.get 3 = KA.cpuLocal) (globals : Feed.Globals img w.mem fresh)
    (feed : Feed.Log.Post w s lo hi) (done : Release.Done s v lo hi)
    (dispatch : Feed.Post v t lo hi KA.roStart) : Ready t lo (hi-lo) := by
  have g := done.globals (globals.log feed)
  refine ⟨(dispatch.keeps _ (by decide)).trans done.stack,?_,dispatch.base,dispatch.bytes,?_,?_,?_⟩
  · exact (dispatch.keeps _ (by decide)).trans
      (done.gp.trans ((feed.keeps _ (by decide)).trans gp))
  · rw [dispatch.mem]; exact done.space
  · rw [dispatch.mem]; exact g.current
  · rw [dispatch.mem]; exact g.count

theorem Post.pool (h : Post s t lo bytes) (g : Buddy.Clear s.mem) : Buddy.Clear t.mem := by
  apply Buddy.Clear.move g
  intro a k here old
  have full : apart (physical (sp+24)) 104 Borrow.buddyPA Borrow.buddySize ∧
      apart Feed.counter 8 Borrow.buddyPA Borrow.buddySize := by decide +kernel
  unfold Buddy.inside at here
  refine h.keep old ?_ ?_ <;> unfold apart at full ⊢ <;> omega

theorem Post.ro {img : Image} (h : Post s t lo bytes) (g : ReadOnly img s.mem) :
    ReadOnly img t.mem := by
  intro a k hit
  have span : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact h.keep (g hit) (.inl (Nat.le_trans (by decide +kernel) span.1))
    (.inr (Nat.le_trans span.2 (by decide +kernel)))

theorem post (h : Ready s lo bytes) (id : Current.Post (called s lo bytes status) t 0)
    (word : Word s.mem Feed.counter 8 old) :
    Post s (counted (selected t lo) bytes old) lo bytes := by
  have frame := Callee.footprint s layout
  have mem : (selected t lo).mem = (Callee.pushed sp s).mem := id.mem
  have inc : Writes (Callee.pushed sp s).mem (counted (selected t lo) bytes old).mem Feed.counter 8 := by
    change Writes _ (put _ _ _ (selected t lo).mem) _ _
    rw [mem]
    exact Writes.store _ _ _ _
  refine ⟨id.keeps 2 (by decide),(id.keeps 3 (by decide)).trans h.gp,id.keeps 8 (by decide),
    id.keeps 9 (by decide),rfl,rfl,id.keeps 18 (by decide),
    fun hit => inc.has (frame.has (h.space hit)),?_,⟨old,word,?_⟩,_,frame,inc⟩
  · exact (Callee.saved h.space layout).keep inc
  change Word (put _ _ _ (selected t lo).mem) _ _ _
  rw [mem]
  exact same (frame.has h.count) _

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s lo bytes) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t lo bytes := by
  let x := lowerMstatus cfg.mstatus
  have beginRun := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (pushRun h)
  have off := M0.Runtime.Atomic.statusMaskWith cpu hc access (pushed s bytes) csrPC movePC
    10 18 csrRows[0].2 csrRows[1].2
  have callRun := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callRun h x)
  have first : Binary.path phys K cpu cfg entry (s.own cpu) before Current.entry
      ((called s lo bytes x).own cpu) := (beginRun.append off).append callRun
  obtain ⟨t,helper,id⟩ := Current.path cpu hc bank access (current h x)
  have routeRun := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (selectRun (t := t) (lo := lo) id.value (id.keeps _ (by decide)))
  obtain ⟨old,word⟩ := h.count
  have loaded : Word (selected t lo).mem Feed.counter 8 old := by
    change Word t.mem _ _ _
    rw [id.mem]
    exact (Callee.footprint s layout).keep word (by decide +kernel)
  have update := count cpu hc access (s := selected t lo) (bytes := bytes) rfl
    (id.keeps 8 (by decide)) loaded
  exact ⟨_,(first.append helper).append (routeRun.append update),post h id word⟩

theorem valid (h : Ready s lo bytes) :
    (contract (GF := GF) cpu s lo bytes).Valid phys K cpu cfg := by
  obtain ⟨t,p,post⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply p.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Add
