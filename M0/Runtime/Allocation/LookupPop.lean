import M0.Code.Advance
import M0.Runtime.Allocation.LookupGate

/-! Restore all ten saved registers and the original stack pointer
before returning through the saved halfword-aligned link. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def restored (r t : RegMap) :=
  let t := t.set 1 (r.get 1)
  let t := t.set 8 (r.get 8)
  let t := t.set 9 (r.get 9)
  let t := t.set 18 (r.get 18)
  let t := t.set 19 (r.get 19)
  let t := t.set 20 (r.get 20)
  let t := t.set 21 (r.get 21)
  let t := t.set 22 (r.get 22)
  let t := t.set 23 (r.get 23)
  let t := t.set 24 (r.get 24)
  t.set 2 (r.get 2)

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap}

theorem pop (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (m : Memory) (slots : Slots r st off) (top : r.get 2 = addr (off+192))
    (even : (r.get 1).toNat % 2 = 0) :
    program.run c.bank popPC (frame u st m) 1 =
      some (r.get 1,frame (restored r u) st m) ∧ Returned r (restored r u) := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := l.before
  have inc : applyWord (· + ·) (u.get 2) 192 = r.get 2 := by
    rw [applyWord_eq,h.sp,top]
    exact Runtime.Stack.plus off 192
  refine ⟨?_,rfl,rfl,h.gp,h.tp,rfl,rfl,rfl,?_⟩
  · rw [one Blocks.cpuProperty_at82]
    simp only [sites,Blocks.cpuProperty_at82,basic,Option.getD_some]
    rw [Ascii.restoreAt c 1 off 184 (rv_next% popPC [1]) (r.get 1) (by exact h.sp) l.aligned
          (by omega) slots.r1,
        Ascii.restoreAt c 8 off 176 (rv_next% popPC [2]) (r.get 8) (by exact h.sp) l.aligned
          (by omega) slots.r8,
        Ascii.restoreAt c 9 off 168 (rv_next% popPC [3]) (r.get 9) (by exact h.sp) l.aligned
          (by omega) slots.r9,
        Ascii.restoreAt c 18 off 160 (rv_next% popPC [4]) (r.get 18) (by exact h.sp) l.aligned
          (by omega) slots.r18,
        Ascii.restoreAt c 19 off 152 (rv_next% popPC [5]) (r.get 19) (by exact h.sp) l.aligned
          (by omega) slots.r19,
        Ascii.restoreAt c 20 off 144 (rv_next% popPC [6]) (r.get 20) (by exact h.sp) l.aligned
          (by omega) slots.r20,
        Ascii.restoreAt c 21 off 136 (rv_next% popPC [7]) (r.get 21) (by exact h.sp) l.aligned
          (by omega) slots.r21,
        Ascii.restoreAt c 22 off 128 (rv_next% popPC [8]) (r.get 22) (by exact h.sp) l.aligned
          (by omega) slots.r22,
        Ascii.restoreAt c 23 off 120 (rv_next% popPC [9]) (r.get 23) (by exact h.sp) l.aligned
          (by omega) slots.r23,
        Ascii.restoreAt c 24 off 112 (rv_next% popPC [10]) (r.get 24) (by exact h.sp) l.aligned
          (by omega) slots.r24,
        Runtime.Stack.core (rv_next% popPC [11]) 2 (applyWord (· + ·) (u.get 2) 192),inc]
    have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
      rw [withWord_eq,BitVec.add_zero,Ascii.jump_eq even]
    conv => rhs; arg 1; arg 1; rw [← ret]
    rfl
  intro d lo bound
  have choices : d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 := by
    have split : d.toNat = 19 ∨ d.toNat = 20 ∨ d.toNat = 21 ∨ d.toNat = 22 ∨ d.toNat = 23 ∨ d.toNat = 24 ∨ d.toNat = 25 ∨ d.toNat = 26 ∨ d.toNat = 27 := by omega
    rcases split with v19 | v20 | v21 | v22 | v23 | v24 | v25 | v26 | v27
    · left; exact BitVec.eq_of_toNat_eq v19
    · right; left; exact BitVec.eq_of_toNat_eq v20
    · right; right; left; exact BitVec.eq_of_toNat_eq v21
    · right; right; right; left; exact BitVec.eq_of_toNat_eq v22
    · right; right; right; right; left; exact BitVec.eq_of_toNat_eq v23
    · right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq v24
    · right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq v25
    · right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq v26
    · right; right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq v27
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact h.high.1 | exact h.high.2.1 | exact h.high.2.2

end M0.Runtime.Allocation.Processors.Lookup
