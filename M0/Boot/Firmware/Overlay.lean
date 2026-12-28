import M0.Boot.Firmware.ResetMemory

/-! The fit checks compare the bytes of the firmware overlay with
the words of the reset stub and the fixed fallback handler. Their
truth is independent of the selected hart or DTB address. -/
namespace M0.Reset
open MachCSL LeanRV64D M0.Bare
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

theorem Args.handlerFits (a : Args) : a.fits vector Sbi.fallbackWords = true := by kernel_rfl

private theorem atWord (a : Args) (ws : List (BitVec 32)) (n : Nat)
    (bound : n + ws.length ≤ 23)
    (same : ∀ j < ws.length, a.program[n+j]? = ws[j]?) :
    a.fits (pc + BitVec.ofNat 64 (4 * n)) ws = true := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    rw [Args.fits,Bool.and_eq_true]
    rw [List.length_cons] at bound
    constructor
    · rw [List.all_eq_true]
      intro j mem
      have bj := List.mem_range.mp mem
      have pos : (pc + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 j).toNat =
          pc.toNat + (4 * n+j) := by
        have base : pc.toNat = 0x80000000 := rfl
        rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        omega
      have lim : 4 * n+j < 0x100 := by omega
      have current : a.program[n]? = some w := by simpa using same 0 (by simp)
      dsimp only
      rw [pos,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq]
      refine ⟨⟨decide_eq_true (by omega),decide_eq_true (by unfold size; omega)⟩,?_⟩
      rw [Nat.add_sub_cancel_left,Args.byte,ite_eq_left lim,
        show (4 * n+j)/4 = n by omega, show (4 * n+j)%4 = j by omega,current]
      rfl
    · rw [show pc + BitVec.ofNat 64 (4 * n) + 4 = pc + BitVec.ofNat 64 (4 * (n+1)) by
        rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,← BitVec.add_assoc]
        rfl]
      refine ih (n+1) (by omega) ?_
      intro j hj
      rw [show n+1+j = n+(j+1) by omega,same (j+1) (by simp; omega)]
      rfl

theorem Args.programFits (a : Args) : a.fits pc a.program = true :=
  atWord a a.program 0 (by rw [length]) (by intro j _; rw [Nat.zero_add])

end M0.Reset
