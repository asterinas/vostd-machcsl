import M0.Runtime.Metadata.Borrow.Entry
import M0.Runtime.Format.Unlock.Spec
import M0.Runtime.EarlyBootPost
import Batteries.Tactic.OpenPrivate

/-! The preemption counter is part of the CPU-local data segment.
Recover its readability from the early boot postcondition, then track
its value through descriptor allocation, initialization and the borrow
prologue. The value need not be zero on entry. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open Report (Word)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

namespace Metadata.Borrow

open private slots location from M0.Runtime.Metadata.Borrow.Entry

def preemptPA : PAddr := physical KA.preemptInfo

theorem preemptAddr : preemptPA = (KA.highPA KA.preemptInfo) := by decide +kernel

variable {b : BootConfig} {s t u : State} {xs : Bytes} {n : Nat} {x : BitVec 32}

def ApartFromSetup (a : PAddr) (k : Nat) : Prop :=
  (a.toNat + k ≤ Input.Tail.apPA.toNat ∧ a.toNat < Input.Tail.apPA.toNat) ∧
  apart metaFrame.slot 8 a k ∧ apart Report.alloc 4 a k ∧
  apart bump 8 a k ∧ apart (Report.alloc+0x38) 8 a k ∧ apart Report.alloc 1 a k

instance (a : PAddr) (k : Nat) : Decidable (ApartFromSetup a k) := by
  unfold ApartFromSetup
  infer_instance

/-- The allocator writes the stack and cursor fields before the descriptor
loop. Everything else below the managed area retains its old value. -/
theorem preserved {a : PAddr} {k : Nat} {v : BitVec (8*k)}
    (p : Plan b) (d : Descriptor.Through b s xs t n)
    (word : Word s.mem a k v) (sep : ApartFromSetup a k := by decide +kernel) :
    Word t.mem a k v := by
  obtain ⟨_,entry,init⟩ := d.execution
  obtain ⟨lo,slot,lock,low,high,unlock⟩ := sep
  have miss : (Descriptor.spanFor b xs).covers a k ≠ true := by
    intro hit
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le lo.2 (Descriptor.above p)) (View.inside_iff.mpr hit).1
  have old : Word (Descriptor.extend b s xs).mem a k v := (cons_word miss).mpr word
  refine init.keep ?_ (.inr (Nat.le_trans lo.1 (Descriptor.above p)))
  have step := other (other old slot Descriptor.returnPC) lock (1 : BitVec 32)
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]
    exact other (other step low _) unlock _
  rw [e]
  exact other (other step high _) unlock _

theorem Post.offFrame {a : PAddr} {k : Nat} {v : BitVec (8*k)}
    (post : Post t u) (sp : t.regs.get 2 = FrameMeta.metaSP)
    (old : Word t.mem a k v)
    (clear : slots.all (fun x => decide (apart (physical x) 8 a k)) = true := by decide +kernel) :
    Word u.mem a k v := by
  apply post.keep old
  intro item hi
  have inside : item.1 ∈ slots := by rw [← location sp]; exact List.mem_map_of_mem hi
  exact of_decide_eq_true (List.all_eq_true.mp clear _ inside)

theorem Post.guardWords (p : Plan b) (gp : bootGP s.regs) (word : Word s.mem preemptPA 4 x)
    (h : Descriptor.Through b s xs t n) (post : Post t u) :
    bootGP u.regs ∧ Word u.mem preemptPA 4 x := by
  constructor
  · unfold bootGP
    rw [post.regs]
    exact h.gp.trans gp
  exact post.offFrame h.stack (preserved p h word)

theorem atGuard (p : Plan b) (gp : bootGP s.regs) (read : Has s.mem preemptPA 4)
    (h : Descriptor.Through b s xs t n) (post : Post t u) :
    bootGP u.regs ∧ Has u.mem preemptPA 4 := by
  obtain ⟨x,word⟩ := read
  obtain ⟨live,after⟩ := post.guardWords p gp word h
  exact ⟨live,x,after⟩

end Metadata.Borrow

namespace EarlyBootPost
open Metadata.Borrow (preemptPA)
open Format.Console

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}

/-- Changing the contents of the stack does not change its separation. -/
theorem separated (post : EarlyBootPost b r xs m) (ys : Bytes) :
    View.separated (Node.Cpus.memory ys m) := post.space.sep

/-- The release preserves the region containing the preemption counter. -/
theorem preemptAtResume (post : EarlyBootPost b r xs m) (released : Unlock.Post b ys m q rest) :
    Has (frame q ys rest).mem preemptPA 4 := by
  apply hasInside (post.space.transport (t := (frame q ys rest).mem) released.shape).data
  unfold View.Interval.inside
  decide +kernel

end EarlyBootPost
end M0.Runtime
