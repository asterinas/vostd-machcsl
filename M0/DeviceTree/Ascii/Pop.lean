import M0.DeviceTree.Ascii.Push

/-! Restore every callee-saved register and justify the indirect return
to any halfword-aligned continuation. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def restored (r t : RegMap) :=
  let u := t.set 13 0
  let u := u.set 8 (r.get 8)
  let u := u.set 9 (r.get 9)
  let u := u.set 18 (r.get 18)
  let u := u.set 19 (r.get 19)
  let u := u.set 20 (r.get 20)
  let u := u.set 21 (r.get 21)
  let u := u.set 22 (r.get 22)
  let u := u.set 23 (r.get 23)
  let u := u.set 24 (r.get 24)
  let u := u.set 25 (r.get 25)
  let u := u.set 26 (r.get 26)
  let u := u.set 27 (r.get 27)
  u.set 2 (r.get 2)

omit w in
theorem jump_eq {v : PAddr} (e : v.toNat % 2 = 0) : jumpPc v = v := by
  have low : v &&& 1 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change v.toNat &&& (2^1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact e
  have split : (1 : PAddr) ||| 0xfffffffffffffffe#64 = BitVec.allOnes 64 := by decide
  have h := congrArg (fun x => v &&& x) split
  simp only [BitVec.and_or_distrib_left,low,BitVec.zero_or,BitVec.and_allOnes] at h
  exact h

variable {r t : RegMap} {p : PAddr} {n sp out : Nat}

theorem pop (c : Context) (a : Call r sp out p n) (h : Kept (pushed r sp) t)
    (st : Bytes) (m : Memory) :
    program.run c.bank (rv_pc% KA.fromUtf8 [155])
      (frame (t.set 13 0) (body (spill r st (sp-96)) out p n) m) 1 =
      some (r.get 1,frame (restored r t) (packet r st sp out p n) m) := by
  have high := a.high
  have align := a.alignSP
  have before := a.before
  have low := a.low
  have al : (sp-96) % 8 = 0 := by omega
  have e : (t.set 13 0).get 10 = Stack.addr out := h.out.trans a.target
  have esp : t.get 2 = Stack.addr (sp-96) := h.sp
  obtain ⟨v8,v9,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27⟩ := slots a st
  rw [one Blocks.fromUtf8_at155]
  simp only [sites,Blocks.fromUtf8_at155,basic,Option.getD_some]
  rw [saveAt c 10 13 out 0 (rv_pc% KA.fromUtf8 [156]) e a.alignOut (by omega)]
  change Early.run _ (frame (t.set 13 0) (packet r st sp out p n) m) _ _ = _
  rw [restoreAt c 8 (sp-96) 88 (rv_pc% KA.fromUtf8 [157]) (r.get 8)
        (by exact esp) al (by omega) v8,
      restoreAt c 9 (sp-96) 80 (rv_pc% KA.fromUtf8 [158]) (r.get 9)
        (by exact esp) al (by omega) v9,
      restoreAt c 18 (sp-96) 72 (rv_pc% KA.fromUtf8 [159]) (r.get 18)
        (by exact esp) al (by omega) v18,
      restoreAt c 19 (sp-96) 64 (rv_pc% KA.fromUtf8 [160]) (r.get 19)
        (by exact esp) al (by omega) v19,
      restoreAt c 20 (sp-96) 56 (rv_pc% KA.fromUtf8 [161]) (r.get 20)
        (by exact esp) al (by omega) v20,
      restoreAt c 21 (sp-96) 48 (rv_pc% KA.fromUtf8 [162]) (r.get 21)
        (by exact esp) al (by omega) v21,
      restoreAt c 22 (sp-96) 40 (rv_pc% KA.fromUtf8 [163]) (r.get 22)
        (by exact esp) al (by omega) v22,
      restoreAt c 23 (sp-96) 32 (rv_pc% KA.fromUtf8 [164]) (r.get 23)
        (by exact esp) al (by omega) v23,
      restoreAt c 24 (sp-96) 24 (rv_pc% KA.fromUtf8 [165]) (r.get 24)
        (by exact esp) al (by omega) v24,
      restoreAt c 25 (sp-96) 16 (rv_pc% KA.fromUtf8 [166]) (r.get 25)
        (by exact esp) al (by omega) v25,
      restoreAt c 26 (sp-96) 8 (rv_pc% KA.fromUtf8 [167]) (r.get 26)
        (by exact esp) al (by omega) v26,
      restoreAt c 27 (sp-96) 0 (rv_pc% KA.fromUtf8 [168]) (r.get 27)
        (by exact esp) al (by omega) v27]
  have top : applyWord (· + ·) (t.get 2) 0x60 = r.get 2 := by
    rw [applyWord_eq,esp,a.stack]
    change Stack.addr (sp-96) + BitVec.ofNat 64 96 = _
    rw [Stack.plus,Nat.sub_add_cancel low]
  rw [core (rv_pc% KA.fromUtf8 [169]) 2 (applyWord (· + ·) (t.get 2) 0x60),top]
  have ret : withWord (t.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq,BitVec.add_zero,show t.get 1 = r.get 1 from h.ra,jump_eq a.even]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl

omit w in
theorem restored_saved (r t : RegMap) (d : Reg)
    (h : d = 8 ∨ d = 9 ∨ (18 ≤ d.toNat ∧ d.toNat ≤ 27)) :
    (restored r t).get d = r.get d := by
  rcases h with rfl|rfl|h
  · rfl
  · rfl
  have cases : d.toNat = 18 ∨ d.toNat = 19 ∨ d.toNat = 20 ∨ d.toNat = 21 ∨ d.toNat = 22 ∨ d.toNat = 23 ∨ d.toNat = 24 ∨ d.toNat = 25 ∨ d.toNat = 26 ∨ d.toNat = 27 := by omega
  rcases cases with v18 | v19 | v20 | v21 | v22 | v23 | v24 | v25 | v26 | v27
  · rw [show d = 18 from BitVec.eq_of_toNat_eq v18]; rfl
  · rw [show d = 19 from BitVec.eq_of_toNat_eq v19]; rfl
  · rw [show d = 20 from BitVec.eq_of_toNat_eq v20]; rfl
  · rw [show d = 21 from BitVec.eq_of_toNat_eq v21]; rfl
  · rw [show d = 22 from BitVec.eq_of_toNat_eq v22]; rfl
  · rw [show d = 23 from BitVec.eq_of_toNat_eq v23]; rfl
  · rw [show d = 24 from BitVec.eq_of_toNat_eq v24]; rfl
  · rw [show d = 25 from BitVec.eq_of_toNat_eq v25]; rfl
  · rw [show d = 26 from BitVec.eq_of_toNat_eq v26]; rfl
  · rw [show d = 27 from BitVec.eq_of_toNat_eq v27]; rfl

end M0.Runtime.Ascii
