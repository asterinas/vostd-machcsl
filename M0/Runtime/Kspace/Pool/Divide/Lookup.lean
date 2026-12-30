import M0.Runtime.Kspace.Pool.Divide.Prepare
import M0.Runtime.FrameAllocator.Insert.Proof
import M0.Runtime.FrameAllocator.Resolve.Link
import M0.Runtime.FrameAllocator.Enlist.Read
import Batteries.Tactic.OpenPrivate

/-! Read and decrement the order, compute the new right half, and
call the linked get_slot function. The only stores change the order
of the left descriptor and the return buffer on the stack. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open PadIntegral (core branch load)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

def lower (b : BootConfig) (m : Memory) (a : PAddr) (i : Nat) :=
  put (Slot.pa b a 2) 8 (BitVec.ofNat 64 i) m

structure Located (b : BootConfig) (s t : State) (a sp : PAddr) (i : Nat) : Prop where
  keeps : ∀ j : Reg, j ∉ [1,10,11,12,13,27] → t.regs.get j = s.regs.get j
  cursor : t.regs.get 10 = Unused.cursor (right a i)
  addr : t.regs.get 12 = Slot.va (right a i) 5
  rank : t.regs.get 27 = BitVec.ofNat 64 i
  writes : Writes (lower b s.mem a i) t.mem (physical (dst sp)) 16

namespace Locate
open Split (predecessor)
variable (src : Target)
variable {base : PAddr} {cap : Nat} {b : BootConfig} {s t : State} {a sp : PAddr} {req i : Nat} {model : Model}

def read (s : State) (i : Nat) := s.set 27 (BitVec.ofNat 64 (i+1))
def dec (s : State) (i : Nat) := s.set 27 (BitVec.ofNat 64 i)
def shifted (s : State) (i : Nat) := (dec s i).set 10 (Buddy.size i)
def flipped (s : State) (i : Nat) (a : PAddr) := (shifted s i).set 11 (right a i)
def saved (b : BootConfig) (s : State) (i : Nat) (a : PAddr) : State :=
  ⟨(flipped s i a).regs,lower b s.mem a i⟩
def called (b : BootConfig) (s : State) (i : Nat) (a sp : PAddr) :=
  ((saved b s i a).set 10 (dst sp)).set 1 (resumePC src)
def found (t : State) (i : Nat) (a : PAddr) :=
  ((t.set 10 (Unused.cursor (right a i))).set 12 (Slot.va (right a i) 5))

theorem decrement (s : State) (i : Nat) :
    Early.run (predPC src) (read s i) (pred src) imageBank = some ((shiftPC src),dec s i) := by
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.pred) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.pred) (by kernel_rfl)
  all_goals
    unfold read State.set
    erw [Steps.addi (BitVec.ofNat 64 i) (by exact predecessor i),RegMap.set_set_same]
    rfl

theorem flipRun (h : Loop b s a sp req (i+1) model base cap) :
    Early.run (xorPC src) (shifted s i) (flip src) imageBank = some ((storePC src),flipped s i a) := by
  have eq : Buddy.size i ^^^ s.regs.get 19 = right a i := by
    rw [h.address]; exact h.interior.xor h.bound (Nat.lt_succ_self _)
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.flip) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.flip) (by kernel_rfl)
  all_goals
    unfold shifted State.set
    erw [core 11 (right a i) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      erw [eq]; rfl)]
    rfl

theorem callRun (h : Loop b s a sp req (i+1) model base cap) :
    Early.run (callPC src) (saved b s i a) (call src) imageBank =
      some (Resolve.entry,called src b s i a sp) := by
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.call) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.call) (by kernel_rfl)
  all_goals
    unfold saved
    erw [Steps.addi (dst sp) (by exact congrArg (·+16) h.spAt),M0.Runtime.Metadata.Borrow.call Resolve.entry]
    erw [RegMap.set_set_same]
    rfl

theorem ready (p : Plan b) (h : Loop b s a sp req (i+1) model base cap) :
    Resolve.Ready b (called src b s i a sp) (dst sp) (right a i) (resumePC src) := by
  have frame := (h.interior.half h.bound (Nat.lt_succ_self _)).frame
  have edit := Writes.store s.mem (Slot.pa b a 2) 8 (BitVec.ofNat 64 i)
  have high := h.interior.frame.afterDataAt p 2 (by decide)
  refine ⟨rfl,by cases src <;> decide +kernel,rfl,rfl,frame.aligned,⟨?_,?_⟩,
    h.layout.output (fun ok => edit.has (h.space ok))⟩
  · exact edit.keep h.pub.beginAt (.inr (Nat.le_trans (by decide +kernel) high))
  exact edit.keep h.pub.endAt (.inr (Nat.le_trans (by decide +kernel) high))

theorem resumeRun (spAt : t.regs.get 2 = sp)
    (hit : Resolve.Found t.mem (dst sp) (right a i)) :
    Early.run (resumePC src) t (resume src) imageBank = some ((claimPC src),found t i a) := by
  let fail := loadFail src
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.resume) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.resume) (by kernel_rfl)
  all_goals
    erw [load (op := .lbu) (x := 0) hit.1 (congrArg (·+16) spAt),
      branch (dest := fail) false (by decide +kernel)
        (by rfl) (by rfl),
      load (op := .ld) (x := Unused.cursor (right a i)) hit.2
        (by erw [spAt,show dst sp = sp+16 from rfl,BitVec.add_assoc]; rfl),
      Steps.addi (Slot.va (right a i) 5),RegMap.set_set_same]
    rfl

theorem located (post : Resolve.Post b (called src b s i a sp) t (dst sp) (right a i)) :
    Located b s (found t i a) a sp i := by
  refine ⟨?_,rfl,rfl,post.keeps 27 (by decide),post.writes⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  obtain ⟨r1,r10,r11,r12,r13,r27⟩ := hj
  have keep := post.keeps j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨r11,r12,r13⟩)
  simp only [found,State.set,RegMap.get,RegMap.set,ite_eq_right r10,ite_eq_right r12]
  refine keep.trans ?_
  simp only [called,saved,flipped,shifted,dec,State.set,RegMap.get,RegMap.set,ite_eq_right r1,
    ite_eq_right r10,ite_eq_right r11,ite_eq_right r27]

open Iris

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va a 2) (Slot.pa b a 2))
    (h : Loop b s a sp req (i+1) model base cap) :
    ∃ u, Binary.path phys K cpu cfg (loopPC src) (s.own cpu) (lookupRows src) (claimPC src) (u.own cpu) ∧
      Located b s u a sp i := by
  have fetch := Enlist.load cpu hc access (s := s) dyn (loopPC src) (orderRow src) 20 27 16
    (BitVec.ofNat 64 (i+1)) (congrArg (·+16) h.cursor) h.owned.order
    (by cases src <;> rfl) (by decide) (by cases src <;> decide +kernel)
  have sub := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (decrement src s i)
  have shift := Buddy.shiftAt cpu hc access (shiftPC src) 10 23 27 (shiftRow src)
    (s := dec s i) (v := Buddy.size i) (by
      change s.regs.get 23 <<< Sail.BitVec.extractLsb (BitVec.ofNat 64 i) 5 0 = _
      rw [h.page,Buddy.shift_eq (Nat.lt_of_succ_lt h.bound)])
    (by cases src <;> rfl) (by cases src <;> decide +kernel) (by decide)
    (by cases src <;> decide +kernel)
  have flip := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (flipRun src h)
  have store := Fill.store cpu hc access (s := flipped s i a) dyn (storePC src) (storeRow src) 20 27 16
    (BitVec.ofNat 64 i) (congrArg (·+16) h.cursor) rfl ⟨_,h.owned.order⟩
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have jump := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callRun src h)
  have f := (h.interior.half h.bound (Nat.lt_succ_self _)).frame
  obtain ⟨t,exec,post⟩ := Resolve.run (ready src p h)
  rw [Resolve.trace_hit f] at exec
  have slot := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  have returnPC := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (resumeRun src ((post.keeps 2 (by decide)).trans h.spAt) (post.hit f))
  cases src
  all_goals
    have path := (((fetch.append sub).append shift).append flip).append store
    exact ⟨_,((path.append jump).append slot).append returnPC,located _ post⟩

end Locate
end M0.Runtime.Kspace.Pool.Divide
