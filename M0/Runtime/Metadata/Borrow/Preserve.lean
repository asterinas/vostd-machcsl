import M0.Runtime.Metadata.Borrow.Entry
import M0.Runtime.Format.Unlock.Spec
import M0.Runtime.Transport.Layout
import Batteries.Tactic.OpenPrivate

/-! The preemption counter is part of the CPU-local data segment.
Recover its readability from the actual pre-formatting run, then track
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

def preemptPA : PAddr := physical (KA.cpuLocal + 0x578)

theorem preemptAddr : preemptPA = 0x8028b980 := by decide +kernel

variable {b : BootConfig} {s t u : State} {xs : Bytes} {n : Nat} {x : BitVec 32}

theorem preserved (p : Plan b) (h : Descriptor.Through b s xs t n)
    (word : Word s.mem preemptPA 4 x) : Word t.mem preemptPA 4 x := by
  obtain ⟨q,entry,init⟩ := h.execution
  have miss : (Descriptor.spanFor b xs).covers preemptPA 4 ≠ true := by
    intro hit
    have lo : preemptPA.toNat < Input.Tail.apPA.toNat := by decide +kernel
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le lo (Descriptor.above p)) (View.inside_iff.mpr hit).1
  have old : Word (Descriptor.extend b s xs).mem preemptPA 4 x := (cons_word miss).mpr word
  refine init.keep ?_ (.inr (Nat.le_trans (by decide +kernel) (Descriptor.above p)))
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  all_goals
    rw [e]
    exact other (other (other (other old (by decide +kernel) _) (by decide +kernel) _)
      (by decide +kernel) _) (by decide +kernel) _

private theorem disjointSlots : ∀ a ∈ slots, apart (physical a) 8 preemptPA 4 := by
  have test : slots.all (fun a => decide (apart (physical a) 8 preemptPA 4)) = true := by
    decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp test _ ha)

theorem Post.guardWords (p : Plan b) (gp : bootGP s.regs) (word : Word s.mem preemptPA 4 x)
    (h : Descriptor.Through b s xs t n) (post : Post t u) :
    bootGP u.regs ∧ Word u.mem preemptPA 4 x := by
  constructor
  · unfold bootGP
    rw [post.regs]
    exact h.gp.trans gp
  apply post.keep (preserved p h word)
  intro item hi
  apply disjointSlots
  rw [← location h.stack]
  exact List.mem_map_of_mem hi

theorem atGuard (p : Plan b) (gp : bootGP s.regs) (read : Has s.mem preemptPA 4)
    (h : Descriptor.Through b s xs t n) (post : Post t u) :
    bootGP u.regs ∧ Has u.mem preemptPA 4 := by
  obtain ⟨x,word⟩ := read
  obtain ⟨live,after⟩ := post.guardWords p gp word h
  exact ⟨live,x,after⟩

end Metadata.Borrow

namespace Input
open Metadata.Borrow (preemptPA)
open Format.Console

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem preemptAtResume {img : Image} {n : Nat} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}
    (geo : Geometry.Suitable i.config)
    (initial : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (KA.fmtWrite,frame r xs m))
    (released : Unlock.Post i.config ys m q rest) :
    Has (frame q ys rest).mem preemptPA 4 := by
  have space : Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    spaceTail i img k _ _ _ (i.separatedStart k img (geo.room i.supported.valid).dtb)
  have shape : (frame q ys rest).mem.map View.area =
      (i.tailStart k img (i.handoffFile k)).mem.map View.area :=
    released.shape.trans (runShape initial)
  apply hasInside (space.transport shape).data
  unfold View.Interval.inside
  decide +kernel

end Input
end M0.Runtime
