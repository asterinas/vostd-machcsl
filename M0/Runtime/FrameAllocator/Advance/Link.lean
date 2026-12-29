import M0.Runtime.FrameAllocator.Advance.Proof
import M0.Runtime.FrameAllocator.Submit.Geometry

/-! Identify the first call in the actual normalized table. Each
subsequent call follows the same schedule for any legal cursor pair.
The final result recovers both bounds from the caller's saved frame. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize Iris
open Scan (Interval)
open Schedule (Job pair)

set_option maxRecDepth 65536
set_option maxHeartbeats 1150000

def first (b : BootConfig) : Job :=
  ⟨1,(layoutFor b).regions[1]'(show 1 < 6 by decide),Submit.firstItem⟩

def schedule (b : BootConfig) (c : Cursors) :=
  Schedule.all (lower b c.low.tail) (upper b c.high.tail) (layoutFor b).regions

variable {b : BootConfig} {c : Cursors} {ram : FreeRAM} {img : Image} {s t : State}

theorem firstHead (p : Plan b) (supply : Captured.Supply b c ram) :
    (schedule b c).head? = some (first b) := by
  rw [schedule,Schedule.all,Schedule.hit _ _ (Submit.location b) (show 1 < 6 by decide),
    List.head?_append,List.head?_map,Iterator.visits_head,pair,Submit.source_eq p]
  erw [(Submit.chosen p supply).2]
  rfl

theorem firstValue (p : Plan b) (supply : Captured.Supply b c ram) :
    (first b).value (lower b c.low.tail) (upper b c.high.tail) = Submit.initial b := by
  unfold Schedule.Job.value first pair
  dsimp only
  rw [Submit.source_eq p]
  exact (Submit.chosen p supply).1

theorem firstArgs (p : Plan b) (h : Submit.Post b c img s t) :
    Sweep.Args 6 (lower b c.low.tail) (upper b c.high.tail) (first b) t := by
  unfold Sweep.Args first pair
  dsimp only
  rw [Submit.source_eq p]
  exact h.args

variable {rs : List Region} {r : RegMap} {a : Arena} {low high : PAddr}
    {x : Job} {xs : List Job} {lo hi : Interval} {n : Nat}

theorem Post.returned (post : Post n lo hi none r s t) :
    t.regs.get 2 = r.get 2 ∧ t.regs.get 8 = r.get 10 ∧ t.regs.get 9 = r.get 11 :=
  ⟨post.done rfl 2 (by decide),post.done rfl 8 (by decide),post.done rfl 9 (by decide)⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready rs a low high x r s)
    (suffix : (x::xs) <:+ Schedule.all (lower a low) (upper a high) rs) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (dest xs.head?) (t.own cpu) ∧
      Post rs.length (lower a low) (upper a high) xs.head? r s t := by
  obtain ⟨t,exec,post⟩ := run h suffix
  exact ⟨t,exec.path cpu hc bank access,post⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready rs a low high x r s)
    (suffix : (x::xs) <:+ Schedule.all (lower a low) (upper a high) rs) :
    (contract (GF := GF) cpu rs.length (lower a low) (upper a high) xs.head? r s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h suffix)

end M0.Runtime.FrameAllocator.Advance
