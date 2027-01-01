import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.PageEntry.Logic
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Check the encoded physical address, restore the return address
from the callee frame, and compose both ISA branches. -/
namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core adjust branch)
open Encode (localSP)
open Update (fromReprPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000
open Encode (slot link savedRA scratch addressMask guardMask pageBits)

def finishOps : List Instruction :=
  let p := check
  [⟨p,p+2,.core (.simple (.addi 11 0 0xfff))⟩,
   ⟨p+2,p+4,.core (.simple (.slli 11 11 0x36))⟩,
   ⟨p+4,p+8,.core (.simple (.addi 11 11 0x3ff))⟩,
   ⟨p+8,p+10,.core (.simple (.and 11 11 10))⟩,
   ⟨p+10,p+12,.store .sd 2 11 0x0⟩,
   ⟨p+12,p+14,.core (.simple (.branch .BNE 11 0 0x42))⟩,
   ⟨p+14,p+18,.core (.simple (.lui 11 0xffc00))⟩,
   ⟨p+18,p+20,.core (.simple (.srli 10 10 0x2))⟩,
   ⟨p+20,p+22,.core (.simple (.srli 11 11 0xc))⟩,
   ⟨p+22,p+24,.core (.simple (.and 10 10 11))⟩,
   ⟨p+24,p+26,.core (.or 10 10 12)⟩,
   ⟨p+26,p+28,.load .ld 1 2 0x8⟩,
   ⟨p+28,p+30,.core (.simple (.addi 2 2 0x10))⟩,
   ⟨p+30,p+32,.core (.jalr 0 1 0)⟩]

theorem finishDecoded : finish.map Site.instruction = finishOps := by kernel_rfl

def result (r : RegMap) (a : PAddr) (ext : BitVec 8) (exec : Bool) :=
  let u := (combined r a ext (enabled ext) exec).set 11 0
  let v := ((u.set 11 0xffffffffffc00000).set 10 (a >>> 2)).set 11 addressMask
  let w := (v.set 10 (pageBits a)).set 10 (value a ext exec)
  (w.set 1 (r.get 1)).set 2 (r.get 2)

variable {s t : State} {a : PAddr} {ext : BitVec 8} {exec : Bool}

theorem encode (h : Ready s a ext exec) :
    Early.run check ⟨combined s.regs a ext (enabled ext) exec,Encode.saved s⟩ finish imageBank =
      some (jumpPc (s.regs.get 1),⟨result s.regs a ext exec,scratch s⟩) := by
  have temp : Has (Encode.saved s) (slot s.regs) 8 := h.localSlot.put _ _ _
  have ret : PadIntegral.Read imageBank (scratch s) (savedRA s.regs) 8 (s.regs.get 1) :=
    ⟨h.hi,other (same h.linkSlot _) (.inl (Nat.le_of_eq h.contiguous.symm)) _⟩
  apply Instruction.link finishDecoded
  unfold finishOps
  erw [core 11 (-1),core 11 0xffc0000000000000,RegMap.set_set_same,
    core 11 guardMask,RegMap.set_set_same,Segment.mask 0 (by exact h.check),RegMap.set_set_same,
    Segment.store (op := .sd) h.lo temp 0
      (by change localSP s.regs + 0 = _; exact BitVec.add_zero _),
    branch (dest := (rv_next% check [27])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    core 11 0xffffffffffc00000,Segment.shr (a >>> 2),core 11 addressMask,
    Segment.mask (pageBits a),core 10 (value a ext exec)
      (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    PadIntegral.load (op := .ld) ret,
    adjust (s.regs.get 2) (by
      change s.regs.get 2 + (-16) + 16 = _
      rw [BitVec.add_assoc]; exact BitVec.add_zero _),
    PadIntegral.jump (dest := jumpPc (s.regs.get 1)) (by rfl)]
  rfl

theorem postOf (h : Ready s a ext exec) :
    Post s ⟨result s.regs a ext exec,scratch s⟩ a ext exec := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · have hi := Writes.store s.mem (link s.regs) 8 (s.regs.get 1)
    have lo := Writes.store (Encode.saved s) (slot s.regs) 8 0
    have addr := h.contiguous
    exact (hi.widen (by omega) (by omega)).trans (lo.widen (Nat.le_refl _) (by omega))
  intro i hi
  by_cases ra : i = 1
  · subst i; rfl
  by_cases sp : i = 2
  · subst i; rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨x5,x6,x10,x11,x12,x13,x14,x15,x16,x17⟩ := hi
  simp only [result,combined,tested,loaded,selected,RegMap.get,RegMap.set,ite_eq_right ra,
    ite_eq_right sp,ite_eq_right x5,ite_eq_right x6,ite_eq_right x10,ite_eq_right x11,
    ite_eq_right x12,ite_eq_right x13,ite_eq_right x14,ite_eq_right x15,ite_eq_right x16,
    ite_eq_right x17]

theorem run (h : Ready s a ext exec) :
    ∃ t, Early.run fromReprPC s (sites (enabled ext)) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post s t a ext exec := by
  have input := Early.run_chain (dispatch h) (readInputs h)
  have tested := Early.run_chain input (testAD h)
  have selected := Early.run_chain tested (chooseAD _ _ _)
  have flags := Early.run_chain selected (combine _ _ _ _ _ exec)
  exact ⟨_,Early.run_chain flags (encode h),postOf h⟩

end M0.Runtime.Metadata.Borrow.PageEntry
