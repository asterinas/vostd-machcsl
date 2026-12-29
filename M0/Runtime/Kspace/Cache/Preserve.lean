import M0.Runtime.Kspace.Cache.Seed
import M0.Runtime.Kspace.Record.Preserve
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.FrameAllocator.Drain.Trace
import M0.Runtime.Format.Inventory

/-! Carry the CPU-local cache and pool words through the live descriptor mapping,
the entire buddy initialization schedule and the page-table constructor.
The byte counter at gp + 0xa0 ends immediately before the borrow flag. -/
namespace M0.Runtime.Kspace.Cache.Seed
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {m rest : Memory} {xs ys : Bytes}
    {r q : RegMap} {origin s t u v w : State} {pool : FreeRAM} {tree : Tree.Model}

theorem release (h : Seed img (Node.Cpus.memory xs m))
    (released : Format.Console.Unlock.Post b ys m q rest) :
    Seed img (frame q ys rest).mem :=
  fun c => released.writes.keep (h.newStack ys c) (by cases c <;> decide +kernel +revert)

theorem descriptors (h : Seed img origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) : Seed img s.mem := by
  intro c
  refine Borrow.preserved p done (h c) ?_
  all_goals cases c <;> decide +kernel +revert

theorem snapshot (h : Seed img s.mem) (writes : Slot.Retained s.mem t.mem) :
    Seed img t.mem :=
  fun c => writes.outside (h c) (by cases c <;> decide +kernel +revert)

theorem collect {c : Cursors} (h : Seed img s.mem) (p : Plan b)
    (scan : Inventory.Completed b c s t) (mark : Mark.Loop.Complete b c t u) :
    Seed img u.mem := by
  obtain ⟨_,loop,finish⟩ := mark.trace
  intro x
  have inventory := scan.keep (h x) (by cases x <;> decide +kernel +revert)
  refine finish.keep p (loop.preserved.keep inventory ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals clear inventory; cases x <;> decide +kernel +revert

theorem firstLog {c : Cursors} (h : Seed img s.mem)
    (beginStep : Begin.Post b c s t) (log : FirstLog.Post b c img t u) : Seed img u.mem := by
  obtain ⟨_,take,_,start⟩ := beginStep.trace
  obtain ⟨_,_,submit,record,enter⟩ := log.trace
  intro x
  apply enter.footprint.keep <;> try (cases x <;> decide +kernel +revert)
  apply record.keep <;> try (cases x <;> decide +kernel +revert)
  refine submit.edit.keep (start.writes.keep (take.keep (h x) ?_ ?_ ?_) ?_) ?_ ?_
  all_goals cases x <;> decide +kernel +revert

theorem metadata (h : Seed img origin.mem) (p : Plan b) (all : Input.mappedAll b)
    (gp : bootGP origin.regs) (done : Descriptor.Done b origin xs s)
    (output : Input.metadataPost img b s t pool tree) : Seed img t.mem := by
  obtain ⟨q,prior,used⟩ := output
  rw [ite_eq_left all] at used
  obtain ⟨_,_,history,beginStep,log⟩ := used
  obtain ⟨_,_,_,track,snap,scan,mark⟩ := history.history
  rw [Input.borrowPost,ite_eq_left all.1] at prior
  obtain ⟨_,_,_,_,_,_,entry,walk,published,args,resumed,mapping,left⟩ := prior
  rw [Input.returnPost,ite_eq_left all.2] at left
  obtain ⟨_,_,_,called,_,updated,_,locked,root⟩ := entry
  obtain ⟨_,_,reached⟩ := mapping
  have writes := Slot.untilSnapshot gp done called updated locked root walk published args
    resumed reached.writes left track snap
  exact (((h.descriptors p done).snapshot writes).collect p scan mark).firstLog beginStep log

theorem account {lo hi : PAddr} {fresh : Bool} (h : Seed img s.mem)
    (step : Account.Post img u s t lo hi fresh) : Seed img t.mem := by
  intro c
  refine step.keep (h c) ?_ ?_ ?_ ?_
  all_goals cases c <;> decide +kernel +revert

theorem drain {c : Cursors} {x : Schedule.Job} {jobs : List Schedule.Job} {model : Lists.Model}
    (h : Seed img s.mem) (trace : Drain.Trace b img c r x jobs model s t) : Seed img t.mem := by
  intro cell
  refine trace.keep (h cell) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals cases cell <;> decide +kernel +revert

theorem logged (h : Seed img s.mem) (out : Record.Done s t) : Seed img t.mem := by
  intro c
  refine out.keep (h c) ?_ ?_ ?_ ?_
  all_goals cases c <;> decide +kernel +revert

theorem located (h : Seed img s.mem) (out : Kspace.Next.Post s t) : Seed img t.mem :=
  fun c => out.writes.keep (h c) (by cases c <;> decide +kernel +revert)

end M0.Runtime.Kspace.Cache.Seed
