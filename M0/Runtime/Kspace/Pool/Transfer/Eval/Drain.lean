import M0.Runtime.Kspace.Pool.Transfer.Eval.Separated
import M0.Runtime.FrameAllocator.Drain.Result

/-! Recover buddy exclusion directly from the greedy boot splitter.
A completed range supplies the prefix witness at the next range,
using the strict gap already proved by the drain schedule. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

open M0.Runtime.Pools M0.Regions.Normalize
open Schedule (Job)
open Advance (value schedule)
open Chunk (Prefix following rest progress)

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {lo stop bytes : PAddr}

namespace Separated

theorem feed (ok : Separated g) (prior : Prefix g lo stop)
    (range : Buddy.Range lo bytes) (hi : lo.toNat + bytes.toNat = stop.toNat) :
    Separated (g.feed lo bytes) ∧ Prefix (g.feed lo bytes) stop stop := by
  suffices ∀ fuel, bytes.toNat < fuel →
      Separated (g.feed lo bytes) ∧ Prefix (g.feed lo bytes) stop stop from
    this (bytes.toNat+1) (Nat.lt_succ_self _)
  intro fuel
  induction fuel generalizing g lo bytes with
  | zero => omega
  | succ fuel ih =>
    intro enough
    have step := progress range
    have moved := prior.add range hi
    have preserved := ok.add (prior.other range hi)
    have endpoint := step.exactEnd.trans hi
    rw [Model.feed_step g range]
    by_cases done : rest lo bytes = 0
    · rw [done,Model.feed_zero]
      rw [done] at endpoint
      have eq : following lo bytes = stop := BitVec.eq_of_toNat_eq endpoint
      rw [eq] at moved
      exact ⟨preserved,moved⟩
    have decrease := step.decrease
    exact ih preserved moved (step.more done) endpoint (by omega)

theorem finish (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
    {xs : List Job} (suffix : xs <:+ schedule b c) (ok : Separated g)
    (prior : ∀ j ys, xs = j::ys → Prefix g (value b c j).lo (value b c j).hi) :
    Separated (Drain.finish b c xs g) := by
  induction xs generalizing g with
  | nil => exact ok
  | cons head tail ih =>
    have mem := suffix.mem List.mem_cons_self
    obtain ⟨step,endAt⟩ := ok.feed (prior head tail rfl)
      (Advance.range p supply cov mem) (Drain.span p supply mem)
    apply ih ((List.suffix_cons head tail).trans suffix) step
    intro j ys eq
    subst tail
    exact endAt.resume rfl (Advance.gap p supply suffix List.mem_cons_self)

theorem finalModel (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b) :
    Separated (Drain.finalModel b c) :=
  finish p supply cov List.suffix_rfl (fun _ _ _ mem => by cases mem)
    (fun _ _ _ => Prefix.initial)

end Separated

end M0.Runtime.Kspace.Pool.Transfer.Pools
