import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Encode.Spec
import M0.Runtime.Metadata.Borrow.Update.Proof
import Batteries.Tactic.OpenPrivate

/-! Check both discriminant tests, the child-address assertion,
the pointer encoding, the frame restoration, and the indirect return. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core move adjust jump Read)
open Update (fromReprPC)
open private M0.Runtime.Metadata.Borrow.Update.writeSlot from M0.Runtime.Metadata.Borrow.Update.Proof

set_option maxHeartbeats 2100000
set_option maxRecDepth 65536

def ops : List Instruction :=
  let p := fromReprPC
  [⟨p,p+2,.core (.simple (.addi 2 2 0xff0))⟩,
   ⟨p+2,p+4,.store .sd 2 1 8⟩,
   ⟨p+4,p+8,.load .lbu 11 10 0⟩,
   ⟨p+8,p+10,.core (.simple (.branch .BEQ 11 0 0x32))⟩,
   ⟨p+10,p+12,.core (.simple (.addi 12 0 1))⟩,
   ⟨p+12,p+16,.core (.simple (.branch .BNE 11 12 0x36))⟩,
   ⟨p+16,p+18,.load .ld 11 10 8⟩,
   ⟨p+18,p+20,.core (.simple (.addi 12 0 0xfff))⟩,
   ⟨p+20,p+24,.load .lbu 10 10 1⟩,
   ⟨p+24,p+26,.core (.simple (.slli 12 12 54))⟩,
   ⟨p+26,p+30,.core (.simple (.addi 12 12 0x3ff))⟩,
   ⟨p+30,p+32,.core (.simple (.and 12 12 11))⟩,
   ⟨p+32,p+34,.store .sd 2 12 0⟩,
   ⟨p+34,p+36,.core (.simple (.branch .BNE 12 0 0xfa))⟩,
   ⟨p+36,p+38,.core (.simple (.slli 10 10 2))⟩,
   ⟨p+38,p+42,.core (.simple (.lui 12 0xffc00))⟩,
   ⟨p+42,p+44,.core (.simple (.srli 11 11 2))⟩,
   ⟨p+44,p+46,.core (.simple (.srli 12 12 12))⟩,
   ⟨p+46,p+50,.core (.andi 10 10 0x300)⟩,
   ⟨p+50,p+52,.core (.simple (.and 11 11 12))⟩,
   ⟨p+52,p+54,.core (.or 10 10 11)⟩,
   ⟨p+54,p+58,.core (.simple (.addi 11 10 1))⟩,
   ⟨p+58,p+60,.core (.simple (.add 10 0 11))⟩,
   ⟨p+60,p+62,.load .ld 1 2 8⟩,
   ⟨p+62,p+64,.core (.simple (.addi 2 2 16))⟩,
   ⟨p+64,p+66,.core (.jalr 0 1 0)⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

variable {s t : State} {pa : PAddr} {flags : BitVec 8}

private theorem loadAfterSave {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (h : Read imageBank s.mem a n x) (apartRA : apart (link s.regs) 8 (physical a) n) :
    Read imageBank (saved s) a n x :=
  ⟨h.1,other h.2 apartRA _⟩

private theorem returnSlot (h : Ready s pa flags) :
    Read imageBank (scratch s) (savedRA s.regs) 8 (s.regs.get 1) := by
  exact ⟨h.hi,other (same h.linkSlot _) (.inl (Nat.le_of_eq h.contiguous.symm)) _⟩

private theorem executeAll (h : Ready s pa flags) :
    execute imageBank fromReprPC s ops =
      some (jumpPc (s.regs.get 1),⟨result s.regs pa flags,scratch s⟩) := by
  have tag := loadAfterSave h.tag h.tagAway
  have child := loadAfterSave h.page h.pageAway
  have attrs := loadAfterSave h.attrs h.attrsAway
  have temp : Has (saved s) (slot s.regs) 8 := h.localSlot.put _ _ _
  unfold ops
  erw [adjust (localSP s.regs) (by rfl),
    M0.Runtime.Metadata.Borrow.Update.writeSlot .sd h.hi h.linkSlot (s.regs.get 1),
    PadIntegral.load (op := .lbu) (x := 1) tag (by
      change s.regs.get 10 + 0 = _; exact BitVec.add_zero _),
    PadIntegral.branch (dest := (rv_next% fromReprPC [22])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    core 12 1,
    PadIntegral.branch (dest := (rv_next% fromReprPC [26])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := pa) child,core 12 (-1),
    PadIntegral.load (op := .lbu) (x := flags) attrs,
    core 12 0xffc0000000000000,core 12 guardMask,
    core 12 0 (by
      simp only [Action.compute,computeSimple,applyWord_eq]
      rw [← h.check]
      rfl),
    M0.Runtime.Metadata.Borrow.Update.writeSlot .sd h.lo temp 0
      (by change localSP s.regs + 0 = _; exact BitVec.add_zero _),
    PadIntegral.branch (dest := (rv_next% fromReprPC [96])) false (by decide +kernel) (by rfl) (by kernel_rfl)]
  erw [core 10 (flags.setWidth 64 <<< 2) (by
      simp only [Action.compute,computeSimple,withWord_eq]; rfl),
    core 12 0xffffffffffc00000,
    core 11 (pa >>> 2) (by simp only [Action.compute,computeSimple,withWord_eq]; rfl),
    core 12 addressMask,
    core 10 (flagBits flags) (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    core 11 (pageBits pa) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    core 10 (flagBits flags ||| pageBits pa) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    core 11 (encoded pa flags) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    move (encoded pa flags),PadIntegral.load (op := .ld) (returnSlot h),
    adjust (s.regs.get 2) (by
      change s.regs.get 2 + (-16) + 16 = _
      rw [BitVec.add_assoc]; exact BitVec.add_zero _),
    jump (dest := jumpPc (s.regs.get 1)) (by rfl)]
  rfl

private theorem postOf (h : Ready s pa flags) (regs : t.regs = result s.regs pa flags)
    (mem : t.mem = scratch s) : Result s t pa flags := by
  refine ⟨regs,mem,by rw [regs]; rfl,by rw [regs]; rfl,by rw [regs]; rfl,?_,?_⟩
  · rw [mem]
    have hi := Writes.store s.mem (link s.regs) 8 (s.regs.get 1)
    have lo := Writes.store (saved s) (slot s.regs) 8 0
    have addr := h.contiguous
    exact (hi.widen (by omega) (by omega)).trans (lo.widen (Nat.le_refl _) (by omega))
  intro k a b c
  by_cases ra : k = 1
  · subst k; rw [regs]; rfl
  by_cases sp : k = 2
  · subst k; rw [regs]; rfl
  rw [regs]
  simp only [result,checked,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right ra,ite_eq_right sp]

theorem run (h : Ready s pa flags) :
    ∃ t, Early.run fromReprPC s sites imageBank = some (jumpPc (s.regs.get 1),t) ∧
      Result s t pa flags :=
  ⟨_,Instruction.link linked (executeAll h),postOf h rfl rfl⟩

end M0.Runtime.Metadata.Borrow.Encode
