import M0.Runtime.Kspace.Pool.Divide.IDPath
import M0.Runtime.FrameAllocator.PushFront.Count

/-! A singleton has no predecessor or successor. The list head and
tail both receive the right descriptor pointer. The decrement of s2
and the branch on the requested order occur inside this same tail. -/
namespace M0.Runtime.Kspace.Pool.Divide.Attach
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field)
open PushFront (links)
open Detach (Target)
open Split (predecessor)
open PadIntegral (Read load move branch)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

structure Ready (b : BootConfig) (s : State) (x : PAddr) (req i : Nat) (base : PAddr) (cap : Nat) : Prop where
  list : s.regs.get 22 = Insertion.bucketVA base i
  cursor : s.regs.get 10 = Unused.cursor x
  nil : s.regs.get 11 = 0
  ptr : s.regs.get 12 = Insertion.bucketVA base i+8
  back : s.regs.get 13 = Insertion.bucketVA base i+8
  current : s.regs.get 18 = BitVec.ofNat 64 (i+1)
  requested : s.regs.get 9 = BitVec.ofNat 64 req
  head : Word s.mem (field base i 0) 8 0
  tail : Word s.mem (field base i 8) 8 0
  length : Word s.mem (field base i 16) 8 0
  first : Has s.mem (Slot.pa b x 0) 8
  second : Has s.mem (Slot.pa b x 1) 8
  table : Insertion.Table base cap
  small : i < cap
  le : req ≤ i

def pushed (base : PAddr) (m : Memory) (x : PAddr) (i : Nat) :=
  put (field base i 8) 8 (Unused.cursor x) (put (field base i 0) 8 (Unused.cursor x) m)

def pointed (base : PAddr) (s : State) (x : PAddr) (i : Nat) : State :=
  ⟨(s.regs.set 12 0).set 15 (Insertion.bucketVA base i),pushed base s.mem x i⟩

def counted (base : PAddr) (s : State) (x : PAddr) (i : Nat) :=
  (((pointed base s x i).set 13 0).set 18 (BitVec.ofNat 64 i))

def connected (base : PAddr) (b : BootConfig) (s : State) (x : PAddr) (i : Nat) : State :=
  let u := counted base s x i
  ⟨u.regs,links b x u.mem⟩

def result (base : PAddr) (b : BootConfig) (s : State) (x : PAddr) (i : Nat) : State :=
  let u := connected base b s x i
  ⟨(u.regs.set 13 1).set 22 (Insertion.bucketVA base i + (-32)),put (field base i 16) 8 1 u.mem⟩

def target (src : Target) (req i : Nat) := if req = i then exitPC src else loopPC src

variable (src : Target) {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {x : PAddr} {req i : Nat}

theorem headRun (h : Ready b s x req i base cap) :
    Early.run (headPC src) s (head src ++ tail src) imageBank = some (loadCountPC src,pointed base s x i) := by
  have read : Read imageBank s.mem (Insertion.bucketVA base i+8) 8 0 :=
    ⟨h.table.legalAt i h.small 8,h.tail⟩
  have slot : Has s.mem (field base i 8) 8 := ⟨_,h.tail⟩
  have back : s.regs.get 13 + 0 = Insertion.bucketVA base i+8 := by
    rw [h.back]; exact BitVec.add_zero _
  let badPrev := prevFail src
  let badBack := backFail src
  have jump : src.pick (rv_pc% KA.globalAllocChunk [109]) (rv_pc% KA.localAllocChunk [109]) +
      ((-134 : BitVec 21).signExtend 64) = tailPC src := by cases src <;> decide +kernel
  have even : (tailPC src).toNat % 2 = 0 := by cases src <;> decide +kernel
  let tailTo := tailPC src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (Split.head ++ Split.tail)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (Hart.head ++ Hart.tail)) (by kernel_rfl)
  all_goals
    erw [Segment.deref read h.ptr,move (Insertion.bucketVA base i) (by exact h.list),
      branch (dest := badPrev) false (by decide +kernel)
        (by rfl) (by rfl),
      Segment.store (op := .sd) (h.table.legalAt i h.small 0) ⟨_,h.head⟩ (Unused.cursor x)
        rfl (by exact h.cursor),
      branch (dest := badBack) false (by decide +kernel)
        (by exact congrArg (fun x => bcond .BNE x 0) h.nil) (by rfl),
      Steps.jump tailTo jump even,
      Segment.store (op := .sd) (h.table.legalAt i h.small 8) (slot.put _ _ _) (Unused.cursor x)
        (by exact back) (by exact h.cursor)]
    rfl

theorem readRun (h : Ready b s x req i base cap) :
    Early.run (loadCountPC src) (pointed base s x i) (loadCount src) imageBank =
      some (leftPC src,counted base s x i) := by
  have count : Read imageBank (pushed base s.mem x i) (Insertion.bucketVA base i+16) 8 0 :=
    ⟨h.table.legalAt i h.small 16,other (other h.length (h.table.pair h.small 0 16) _) (h.table.pair h.small 8 16) _⟩
  have pred : s.regs.get 18 + (-1) = BitVec.ofNat 64 i := by rw [h.current,predecessor]
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.loadCount) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.loadCount) (by kernel_rfl)
  all_goals
    unfold pointed
    erw [load (op := .ld) count (by exact congrArg (·+16) h.list),
      Steps.addi (BitVec.ofNat 64 i) (by exact pred)]
    rfl

theorem saveRun (h : Ready b s x req i base cap) :
    Early.run (saveCountPC src) (connected base b s x i) (saveCount src) imageBank =
      some (target src req i,result base b s x i) := by
  have slot : Has s.mem (field base i 16) 8 := ⟨_,h.length⟩
  have ok : Has (connected base b s x i).mem (field base i 16) 8 :=
    (((slot.put _ _ _).put _ _ _).put _ _ _).put _ _ _
  have test : bcond .BGEU (s.regs.get 9) (BitVec.ofNat 64 i) = decide (req = i) := by
    rw [h.requested,Bool.eq_iff_iff,bcond,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,decide_eq_true_eq]
    have small := Nat.lt_of_lt_of_le h.small h.table.capacityOK
    have le := h.le
    omega
  let leave := exitPC src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.saveCount) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.saveCount) (by kernel_rfl)
  all_goals
    unfold connected
    erw [Steps.addi 1,
      Segment.store (op := .sd) (h.table.legalAt i h.small 16) ok 1
        (by exact congrArg (·+16) h.list),
      Steps.addi (Insertion.bucketVA base i+(-32)) (by exact congrArg (·+(-32)) h.list),
      branch (dest := leave) _ (by decide +kernel) (by exact test) (by rfl)]
    simp only [decide_eq_true_eq]
    rfl

end M0.Runtime.Kspace.Pool.Divide.Attach
