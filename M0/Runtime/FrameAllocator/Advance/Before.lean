import M0.Runtime.FrameAllocator.Advance.Held
import M0.Runtime.FrameAllocator.Advance.Link
import M0.Runtime.FrameAllocator.Account.Spec

/-! Keep all iterator state while the logger acquires and releases the
serial port. The saved registers at the method's entry are also the
ones needed after its return, even when it submits multiple blocks. -/
namespace M0.Runtime.FrameAllocator.Advance.Held
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Schedule (Job)
open Take (stack)
open Format

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {rs : List Region} {a : Arena} {low high lo hi : PAddr} {x : Job}
    {root : RegMap} {q r s t u v w i j z : State}

private theorem logging (input : Inputs rs a low high q.mem)
    (saved : Take.Saved (Take.called root) q.mem)
    (sp : root.get 2 = KernelInit.linked.second)
    (args : Sweep.Args rs.length (lower a low) (upper a high) x q)
    (feed : Feed.Log.Post q r lo hi) : Held rs a low high x root r.regs r.mem := by
  have carry {v e : PAddr} (w : PadIntegral.Read imageBank q.mem v 8 e)
      (below : (physical (stack+8)).toNat+8 ≤ (physical v).toNat := by decide +kernel)
      (above : (physical v).toNat+8 ≤ (physical (stack+0xc0)).toNat := by decide +kernel) :
      PadIntegral.Read imageBank r.mem v 8 e :=
    ⟨w.1,feed.keep w.2 (.inl below) (.inr above) (.inr (Nat.le_trans above (by decide +kernel)))
      (.inr (Nat.le_trans above (by decide +kernel)))⟩
  refine ⟨⟨input.table.transport ?_,feed.space,
    ⟨carry input.cached.first,carry input.cached.cursor,carry input.cached.second,carry input.cached.last⟩,
    ⟨carry input.empty.lo,carry input.empty.hi⟩⟩,saved.log feed,sp,
    Resume.log args ⟨input.cached.second,input.cached.last,input.empty⟩ feed⟩
  intro p n v old fld
  apply feed.keep old
  all_goals exact .inl (Nat.le_trans (by decide +kernel) fld.1)

private theorem dispatch (feed : Feed.Log.Post q r lo hi) (log : WriteLog.Post r s lo hi)
    (back : Console.Log.Back s u) (release : Release.Post r u v)
    (dispatch : Feed.Post v w lo hi KA.roStart) :
    ∀ k ∈ Resume.regs, w.regs.get k = r.regs.get k := by
  have done := Release.done log back.toReturned release
  intro k hk
  rw [dispatch.keeps k (of_decide_eq_true (List.all_eq_true.mp
    (show Resume.regs.all (fun j => decide (j ∉ [1,10,11,12,13,14,16])) = true from by decide) k hk))]
  by_cases sp : k = 2
  · subst k; exact done.stack.trans feed.sp.symm
  by_cases s10 : k = 26
  · subst k; exact Release.preserves log release _ (by decide) back.s10
  by_cases s11 : k = 27
  · subst k; exact Release.preserves log release _ (by decide) back.s11
  apply done.savedRegs feed.ra
  simp only [Resume.regs,Format.saved,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide

theorem before (input : Inputs rs a low high q.mem) (saved : Take.Saved (Take.called root) q.mem)
    (sp : root.get 2 = KernelInit.linked.second)
    (args : Sweep.Args rs.length (lower a low) (upper a high) x q)
    (record : Feed.Log.Post q r lo hi) (log : WriteLog.Post r s lo hi)
    (back : Console.Log.Back s u) (release : Release.Post r u v)
    (feed : Feed.Post v w lo hi KA.roStart) (add : Add.Post w i lo (hi-lo))
    (split : Split.Post i j lo (hi-lo)) (choose : Choose.Post j z true lo (hi-lo))
    (call : Chunk.Invoked z t true lo (hi-lo)) :
    Held rs a low high x root w.regs t.mem := by
  have start := logging input saved sp args record
  have done := (Release.done log back.toReturned release).footprint
  have live : Stable r.mem w.mem := by
    rw [feed.mem]
    exact ⟨done.toShape,fun old hit => done.keep old (separate hit) (separate hit)⟩
  have charged := start.restore live (dispatch record log back release feed)
  obtain ⟨_,push,inc⟩ := add.trace
  apply Held.keep _ (.writes call.writes)
  rw [choose.mem]
  exact ((charged.keep (.writes push)).keep (.writes inc)).keep (.writes split.writes)

theorem first {b : BootConfig} {c : Cursors} {img : Image} {entry setup : State}
    (p : Plan b) (sp : entry.regs.get 2 = KernelInit.linked.second)
    (beginStep : Begin.Post b c entry setup) (iter : Submit.Post b c img setup q)
    (record : Feed.Log.Post q r lo hi) (log : WriteLog.Post r s lo hi)
    (back : Console.Log.Back s u) (release : Release.Post r u v)
    (feed : Feed.Post v w lo hi KA.roStart) (add : Add.Post w i lo (hi-lo))
    (split : Split.Post i j lo (hi-lo)) (choose : Choose.Post j z true lo (hi-lo))
    (call : Chunk.Invoked z t true lo (hi-lo)) :
    Held (layoutFor b).regions b c.low.tail c.high.tail (Advance.first b) entry.regs w.regs t.mem :=
  before iter.inputs (beginStep.saved.keep iter.edit.broad) sp (firstArgs p iter)
    record log back release feed add split choose call

end M0.Runtime.FrameAllocator.Advance.Held
