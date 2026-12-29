import M0.Runtime.FrameAllocator.Drain.Spec

/-! Reconstruct the loop invariant after each charging call, using the
actual log, lock, dispatch and split traces. Only the initial call
extracts zeroed globals and classified descriptors from the boot proof. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {r : RegMap} {c : Cursors} {pool : FreeRAM}
    {s t u v q a : State} {m : Memory} {fresh : Bool} {model : Model} {x y : Job} {xs ys : List Job}

theorem Pages.account (h : Pages b c xs q.mem) (p : Plan b) {lo hi}
    (charge : Account.Post img q u s lo hi fresh) : Pages b c xs s.mem := by
  intro j mem a start stop aligned
  obtain ⟨frame,old⟩ := h mem a start stop aligned
  exact ⟨frame,charge.cell p frame old⟩

theorem prepare (p : Plan b) (supply : Captured.Supply b c pool) (mem : x ∈ schedule b c)
    (caller : Caller b c r x q) (stack : Framed u.mem) (size : Has q.mem buddySizePA 8)
    (charge : Account.Post img q u s (value b c x).lo (value b c x).hi fresh)
    (pub : Track.Published (Track.region b) s.mem) (pages : Pages b c (x::xs) s.mem)
    (stored : Lists.Stored b s.mem model)
    (prior : Prefix model (value b c x).lo (value b c x).hi) :
    Ready b img c r x xs model s := by
  obtain ⟨f,i,j,w,v,y,z,g,feed,log,back,release,dispatch,add,splitStep,choose,call⟩ := charge.trace
  have done := Release.done log back.toReturned release
  have globals := done.globals (g.log feed)
  have held := Advance.Held.before (x := x) caller.input caller.saved caller.sp caller.args
    feed log back release dispatch add splitStep choose call
  have sp := (dispatch.keeps 2 (by decide)).trans done.stack
  have moved : Has z.mem buddySizePA 8 := by
    rw [choose.mem]
    obtain ⟨_,push,count⟩ := add.trace
    rw [dispatch.mem] at push
    exact splitStep.writes.has (count.has (push.has (release.writes.has (back.writes.has
      (log.footprint.has (feed.shape.has size))))))
  have init := Saved.initial add splitStep choose dispatch.ra sp moved
  have ro : ReadOnly img s.mem := by
    have before : ReadOnly img z.mem := by
      rw [choose.mem]
      apply splitStep.ro
      apply add.ro
      rw [dispatch.mem]
      exact globals.ro
    intro a k hit
    have span : a.toNat+k ≤ initRoPA.toNat + initRoSize := (View.inside_iff.mpr hit).2
    exact call.writes.keep (before hit) (.inr (Nat.le_trans span (by decide +kernel)))
  have finish : (value b c x).lo.toNat + (Step.bytes b c x).toNat = (value b c x).hi.toNat := by
    have ordered := BitVec.le_of_lt (Advance.bounded p supply mem).nonempty
    rw [Step.bytes,BitVec.toNat_sub_of_le ordered,Nat.add_sub_of_le ordered]
  obtain ⟨_,_,count⟩ := charge.counted
  exact ⟨⟨w.regs,z,call,held,finish,init.invoke call,ro,pub,pages List.mem_cons_self,stored,prior⟩,
    ⟨stack.keep charge.shape,ro,charge.keepFromEntry g.level,charge.keepFromEntry g.custom,
      charge.keepFromEntry g.current,charge.unlocked,_,count⟩,pub,
    fun _ later => pages (List.mem_cons_of_mem _ later)⟩

theorem initial (p : Plan b) (supply : Captured.Supply b c pool)
    (sp : a.regs.get 2 = KernelInit.linked.second)
    (start : Begin.Post b c a v)
    (iter : Submit.Post b c img v q) (stack : Framed u.mem)
    (charge : Account.Post img q u s b.base KA.linked.physBase)
    (pub : Track.Published (Track.region b) s.mem) (state : Mark.Classified b c s.mem) :
    Ready b img c a.regs (Advance.first b) (schedule b c).tail .initial s := by
  have args : Caller b c a.regs (Advance.first b) q :=
    ⟨iter.inputs,start.saved.keep iter.edit.broad,sp,Advance.firstArgs p iter⟩
  have size : Has q.mem buddySizePA 8 := ⟨0,iter.globals.pool (by unfold Buddy.inside; decide +kernel)⟩
  have paid : Account.Post img q u s (value b c (Advance.first b)).lo (value b c (Advance.first b)).hi := by
    rw [Advance.value,Advance.firstValue p supply]
    exact charge
  refine prepare p supply (Advance.firstMem p supply) args stack size paid pub ?_
    (.ofClassified charge.empty charge.listId state) Prefix.initial
  intro j mem addr lo hi aligned
  have present : j ∈ schedule b c := by
    rcases List.mem_cons.mp mem with rfl | later
    · exact Advance.firstMem p supply
    exact List.mem_of_mem_tail later
  exact Advance.free p supply state present ⟨lo,hi⟩ aligned

end M0.Runtime.FrameAllocator.Drain
