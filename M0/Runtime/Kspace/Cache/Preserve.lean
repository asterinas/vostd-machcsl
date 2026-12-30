import M0.Runtime.Kspace.Cache.Seed
import M0.Runtime.Kspace.Record.Preserve
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Kspace.Refill.Account.Drain
import M0.Runtime.Format.Inventory

/-! Carry the CPU-local cache and pool words through the live descriptor mapping,
the entire buddy initialization schedule and the page-table constructor.
The free-byte counter at gp + 0xa0 changes only when the drain charges a job. -/
namespace M0.Runtime.Kspace.Cache
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {img : Image} {b : BootConfig} {m rest : Memory} {xs ys : Bytes}
    {r q : RegMap} {origin s t u v w : State} {pool : FreeRAM} {tree : Tree.Model}

/-- The CPU count is written by the kernel. The cache words come
from the ELF. They share the same preservation argument from the
first metadata message to the allocator return. -/
inductive Field where
  | cpus
  | data (c : Cell)

def Field.addr : Field → PAddr
  | .cpus => KA.highPA KA.numCpus
  | .data c => c.addr

def Field.bytes : Field → Nat
  | .cpus => 4
  | .data _ => 8

def Field.value (img : Image) (b : BootConfig) (counter : PAddr) : (f : Field) → BitVec (8*f.bytes)
  | .cpus => BitVec.ofNat 32 b.harts
  | .data c => Cell.value img counter c

def Live (img : Image) (b : BootConfig) (m : Memory) (counter : PAddr := Cell.free.initial img) :=
  ∀ f : Field, Report.Word m f.addr f.bytes (f.value img b counter)

def credited (img : Image) (b : BootConfig) (c : Cursors) : PAddr :=
  Cell.free.initial img + BitVec.ofNat 64 (Drain.availableBytes b c)

variable {counter : PAddr}

namespace Live

theorem seed (h : Live img b m counter) : Seed img m counter := fun c => h (.data c)

theorem cpus (h : Live img b m counter) :
    Report.Word m (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts) := h .cpus

local macro "check_field " f:ident : tactic =>
  `(tactic| cases ($f) with
    | cpus => decide +kernel
    | data c => cases c <;> decide +kernel +revert)

theorem release (h : Seed img (Node.Cpus.memory xs m))
    (count : Report.Word (Node.Cpus.memory xs m) (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts))
    (released : Format.Console.Unlock.Post b ys m q rest) :
    Live img b (frame q ys rest).mem := by
  intro f
  refine released.writes.keep ?_ (by check_field f)
  cases f with
  | data c => exact h.newStack ys c
  | cpus =>
    have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
        (KA.highPA KA.numCpus) 4 ≠ true := by decide +kernel
    exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
      ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp count)

theorem descriptors (h : Live img b origin.mem) (p : Plan b)
    (done : Descriptor.Done b origin xs s) : Live img b s.mem := by
  intro c
  refine Borrow.preserved p done (h c) ?_
  all_goals check_field c

theorem snapshot (h : Live img b s.mem) (writes : Slot.Retained s.mem t.mem) :
    Live img b t.mem :=
  fun c => writes.outside (h c) (by check_field c)

theorem collect {c : Cursors} (h : Live img b s.mem) (p : Plan b)
    (scan : Inventory.Completed b c s t) (mark : Mark.Loop.Complete b c t u) :
    Live img b u.mem := by
  obtain ⟨_,loop,finish⟩ := mark.trace
  intro x
  have inventory := scan.keep (h x) (by check_field x)
  refine finish.keep p (loop.preserved.keep inventory ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals clear inventory; check_field x

theorem firstLog {c : Cursors} (h : Live img b s.mem)
    (beginStep : Begin.Post b c s t) (log : FirstLog.Post b c img t u) : Live img b u.mem := by
  obtain ⟨_,take,_,start⟩ := beginStep.trace
  obtain ⟨_,_,submit,record,enter⟩ := log.trace
  intro x
  apply enter.footprint.keep <;> try (check_field x)
  apply record.keep <;> try (check_field x)
  refine submit.edit.keep (start.writes.keep (take.keep (h x) ?_ ?_ ?_) ?_) ?_ ?_
  all_goals check_field x

theorem metadata (h : Live img b origin.mem) (p : Plan b) (all : Input.mappedAll b)
    (gp : bootGP origin.regs) (done : Descriptor.Done b origin xs s)
    (output : Input.metadataPost img b s t pool tree) : Live img b t.mem := by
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

theorem publish {c : Cursors} (h : Live img b s.mem) (plan : Plan b)
    (supply : Captured.Supply b c pool)
    (charge : Account.Post img w s t b.base KA.linked.physBase)
    (run : Drain.Complete b img c r t u) :
    Live img b u.mem (credited img b c) := by
  have live (f : Field) (stable : apart Feed.counter 8 f.addr f.bytes)
      (eq : f.value img b (Cell.free.initial img) = f.value img b (credited img b c))
      (stack : apart initStackPA initStackSize f.addr f.bytes)
      (source : apart ListId.counter 8 f.addr f.bytes)
      (lists : apart buddyLockPA buddyPoolBytes f.addr f.bytes ∧ apart buddySizePA 8 f.addr f.bytes)
      (below : f.addr.toNat + f.bytes ≤ Input.Tail.apPA.toNat)
      (port : apart Rust.serialPA 4 f.addr f.bytes) :
      Report.Word u.mem f.addr f.bytes (f.value img b (credited img b c)) := by
    have lock : apart buddyLockPA 4 f.addr f.bytes := by
      have depth : 4 ≤ buddyPoolBytes := by decide +kernel
      unfold apart at lists ⊢; omega
    rw [← eq]
    exact run.keep (charge.keep (h f) stack port stable lock) stack source lists below port stable
  intro f
  cases f with
  | cpus => apply live; all_goals first | rfl | decide +kernel
  | data field =>
    cases field with
    | free => exact Drain.counter plan supply run (charge.credit h.seed.free)
    | _ => apply live <;> first | rfl | decide +kernel +revert

end Live

namespace Seed

theorem logged (h : Seed img s.mem counter) (out : Record.Done s t) : Seed img t.mem counter := by
  intro c
  refine out.keep (h c) ?_ ?_ ?_ ?_
  all_goals cases c <;> decide +kernel +revert

theorem located (h : Seed img s.mem counter) (out : Kspace.Next.Post s t) : Seed img t.mem counter :=
  fun c => out.writes.keep (h c) (by cases c <;> decide +kernel +revert)

end Seed
end M0.Runtime.Kspace.Cache
