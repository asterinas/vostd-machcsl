import M0.Runtime.FrameAllocator.Drain.Proof

/-! Account for each maximal block and each outer call in order.
Only the scheduled jobs contribute to the final concrete list model.
The byte sum here is a natural number, independent of register width. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

def finish (b : BootConfig) (c : Cursors) (xs : List Job) (model : Model) :=
  xs.foldl (fun m x => Step.result b c x m) model

def size (b : BootConfig) (c : Cursors) (xs : List Job) :=
  (xs.map (fun x => (Step.bytes b c x).toNat)).sum

inductive Trace (b : BootConfig) (img : Image) (c : Cursors) (root : RegMap) :
    Job → List Job → Model → State → State → Prop
  | last {x model s t} (step : Step.Post b c x [] root model s t) :
      Trace b img c root x [] model s t
  | more {x y ys model s t u v a} (step : Step.Post b c x (y::ys) root model s u)
      (charge : Account.Post img u v a (value b c y).lo (value b c y).hi false)
      (tail : Trace b img c root y ys (Step.result b c x model) a t) :
      Trace b img c root x (y::ys) model s t

variable {b : BootConfig} {img : Image} {r : RegMap} {c : Cursors} {pool : FreeRAM}
    {s t u v q a : State} {m : Memory} {fresh : Bool} {model : Model} {x y : Job} {xs ys : List Job}

namespace Trace
variable (h : Trace b img c r x xs model s t)
include h

theorem amount : (finish b c (x::xs) model).amount =
    model.amount + BitVec.ofNat 64 (size b c (x::xs)) := by
  induction h with
  | last step =>
    simp only [finish,List.foldl_cons,List.foldl_nil,size,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,BitVec.ofNat_toNat]
    exact step.total
  | @more x y ys model s t u v a step charge tail ih =>
    change (finish b c (y::ys) (Step.result b c x model)).amount = _
    rw [ih,step.total,BitVec.add_assoc]
    simp only [size,List.map_cons,List.sum_cons,BitVec.ofNat_add,BitVec.ofNat_toNat]
    rfl

theorem lists (p : Plan b) : Lists.Stored b t.mem (finish b c (x::xs) model) := by
  induction h with
  | last step => exact step.lists p
  | more _ _ _ ih => exact ih

theorem published : Word t.mem buddyPA 8 (finish b c (x::xs) model).amount := by
  induction h with
  | @last x model s t step =>
    change Word _ _ _ (Step.result b c x model).amount
    rw [step.total]
    exact step.published
  | more _ _ _ ih => exact ih

theorem unlocked : Word t.mem (buddyPA+8) 4 0 := by
  induction h with
  | last step => exact step.unlocked
  | more _ _ _ ih => exact ih

theorem serial (old : Word s.mem Rust.serialPA 4 2) : Word t.mem Rust.serialPA 4 2 := by
  induction h with
  | last step => exact step.serial old
  | more _ charge _ ih => exact ih charge.unlocked

theorem returned : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27],
    t.regs.get k = (Take.called r).get k := by
  induction h with
  | last step => exact step.done rfl
  | more _ _ _ ih => exact ih

theorem keep {a k z} (old : Word s.mem a k z)
    (stack : apart initStackPA initStackSize a k := by decide +kernel)
    (counter : apart ListId.counter 8 a k := by decide +kernel)
    (pool : apart buddyPA buddySize a k := by decide +kernel)
    (below : a.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel)
    (port : apart Rust.serialPA 4 a k := by decide +kernel)
    (calls : apart Feed.counter 8 a k := by decide +kernel) :
    Word t.mem a k z := by
  induction h with
  | last step => exact step.keep old stack counter pool below
  | more step charge _ ih =>
    have sub : buddyPA.toNat ≤ (buddyPA+8).toNat ∧
        (buddyPA+8).toNat + 4 ≤ buddyPA.toNat + buddySize := by decide +kernel
    have lock : apart (buddyPA+8) 4 a k := by unfold apart at *; omega
    exact ih (charge.keepFromEntry (step.keep old stack counter pool below) stack port calls lock)

end Trace

theorem schedule_eq (p : Plan b) (supply : Captured.Supply b c pool) :
    Advance.first b :: (schedule b c).tail = schedule b c := by
  have head := Advance.firstHead p supply
  cases eq : schedule b c with
  | nil => rw [eq] at head; contradiction
  | cons y ys =>
    rw [eq,List.head?_cons] at head
    rw [Option.some.inj head]
    rfl

abbrev Complete (b : BootConfig) (img : Image) (c : Cursors) (r : RegMap) (s t : State) :=
  Trace b img c r (Advance.first b) (schedule b c).tail .initial s t

theorem totals (p : Plan b) (supply : Captured.Supply b c pool) (h : Complete b img c r s t) :
    Lists.Stored b t.mem (finish b c (schedule b c) .initial) ∧
    Word t.mem buddyPA 8 (BitVec.ofNat 64 (size b c (schedule b c))) ∧
    Word t.mem ReturnAdd.totalPA 8 (BitVec.ofNat 64 (size b c (schedule b c))) := by
  have stored := h.lists p
  have visible := h.published
  have total := h.amount
  rw [schedule_eq p supply] at stored visible total
  change _ = 0#64 + _ at total
  rw [BitVec.zero_add] at total
  have count := stored.amount
  rw [total] at visible count
  exact ⟨stored,visible,count⟩

end M0.Runtime.FrameAllocator.Drain
