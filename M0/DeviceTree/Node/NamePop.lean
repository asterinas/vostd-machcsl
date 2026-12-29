import M0.DeviceTree.Node.NameCall
import M0.DeviceTree.Node.Utf8
import M0.DeviceTree.Ascii.Run
import M0.Runtime.Allocation.Memory

/-! A validated property name returns unchanged, including its pointer
and exact byte length. The string-table lookup restores its caller's
stack and preserves every saved register and byte above its frame. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

section
variable [win : Runtime.Stack.Window]

def restored (r : RegMap) (v : PAddr) (n sp : Nat) (ra : PAddr) :=
  let r := ((r.set 10 0).set 10 v).set 11 (index n)
  (r.set 1 ra).set 2 (Runtime.Stack.addr sp)

theorem pop (c : Runtime.Stack.Context) {r u z : RegMap} {st st' : Bytes} (m : Memory)
    {v : PAddr} {n sp : Nat}
    (aligned : sp % 8 = 0) (low : 128 ≤ sp) (high : sp ≤ Runtime.Stack.size)
    (even : (r.get 1).toNat % 2 = 0) (called : Called r u sp v n)
    (valid : Ascii.Result u z (saved r st sp) st' (sp-32) (sp-32) v n) :
    program.run c.bank (rv_pc% KA.strAtOffset [33]) (Runtime.Stack.frame z st' m) 2 =
      some (r.get 1, Runtime.Stack.frame (restored z v n sp (r.get 1)) st' m) := by
  have stack : z.get 2 = Runtime.Stack.addr (sp-32) := valid.sp.trans called.stack
  have al : (sp-32)%8 = 0 := by omega
  have check : program.run c.bank (rv_pc% KA.strAtOffset [33]) (Runtime.Stack.frame z st' m) 1 =
      some ((rv_pc% KA.strAtOffset [35]), Runtime.Stack.frame (z.set 10 0) st' m) := by
    rw [one Blocks.strAtOffset_at33]
    simp only [sites, Blocks.strAtOffset_at33, basic, Option.getD_some]
    rw [Ascii.restoreAt c 10 (sp-32) 0 (rv_pc% KA.strAtOffset [34]) 0 stack al (by omega) valid.ok]
    rfl
  refine Program.chain (n := 1) check ?_
  have ra : read st' (sp-32+24) 8 = r.get 1 := by
    rw [show sp-32+24 = sp-8 by omega]
    have eq : read st' (sp-8) 8 = read (saved r st sp) (sp-8) 8 :=
      Allocation.read_ext _ _ _ _ fun j _ => valid.kept (sp-8+j) (by omega) (by omega)
    rw [eq, saved, read_write]
  have top : applyWord (· + ·) (z.get 2) 32 = Runtime.Stack.addr sp := by
    rw [applyWord_eq, stack]
    change Runtime.Stack.addr (sp-32) + BitVec.ofNat 64 32 = _
    rw [Runtime.Stack.plus, Nat.sub_add_cancel (by omega)]
  rw [one Blocks.strAtOffset_at35]
  simp only [sites, Blocks.strAtOffset_at35, basic, Option.getD_some]
  rw [Ascii.restoreAt c 10 (sp-32) 8 (rv_pc% KA.strAtOffset [36]) v (by exact stack) al (by omega) valid.base,
      Ascii.restoreAt c 11 (sp-32) 16 (rv_pc% KA.strAtOffset [37]) (index n) (by exact stack) al
        (by omega) valid.length,
      Ascii.restoreAt c 1 (sp-32) 24 (rv_pc% KA.strAtOffset [38]) (r.get 1) (by exact stack) al
        (by omega) ra,
      Runtime.Stack.core (rv_pc% KA.strAtOffset [39]) 2 (applyWord (· + ·) (z.get 2) 32), top]
  have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq, BitVec.add_zero, Ascii.jump_eq even]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl

structure Output (r t : RegMap) (st st' : Bytes) (sp : Nat) (v : PAddr) (n : Nat) : Prop where
  ra : t.get 1 = r.get 1
  stack : t.get 2 = Runtime.Stack.addr sp
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  ptr : t.get 10 = v
  len : t.get 11 = index n
  saved : ∀ d : Reg, d = 8 ∨ d = 9 ∨ (18 ≤ d.toNat ∧ d.toNat ≤ 27) → t.get d = r.get d
  kept : ∀ j, (j+128 < sp ∨ sp ≤ j) → st' j = st j

theorem finish (c : Runtime.Stack.Context) {r u : RegMap} {st : Bytes} {m : Memory} {v : PAddr} {n sp : Nat}
    (aligned : sp % 8 = 0) (low : 128 ≤ sp) (high : sp ≤ Runtime.Stack.size)
    (even : (r.get 1).toNat % 2 = 0) (called : Called r u sp v n)
    (text : Ascii.Text c.bank m v n) :
    ∃ blocks t st',
      program.run c.bank KA.fromUtf8 (Runtime.Stack.frame u (saved r st sp) m) blocks =
        some (r.get 1, Runtime.Stack.frame t st' m) ∧ Output r t st st' sp v n := by
  have args : Ascii.Call u (sp-32) (sp-32) v n := by
    refine ⟨called.stack,called.out,called.name,called.len,?_,by omega,by omega,by omega,
      Nat.le_refl _,by omega⟩
    rw [called.ra]
    decide +kernel
  obtain ⟨_,z,st',a,h⟩ := Ascii.runAt c (st := saved r st sp) text args
  rw [called.ra] at a
  have b := pop c m aligned low high even called h
  refine ⟨_,_,st',Program.chain a b,rfl,rfl,?_,?_,rfl,rfl,?_,?_⟩
  · exact h.gp.trans (called.kept 3 (by decide) (by decide) (by decide))
  · exact h.tp.trans (called.kept 4 (by decide) (by decide) (by decide))
  · intro d hd
    have outside : d.toNat < 10 ∨ 17 < d.toNat := by
      rcases hd with rfl|rfl|hh
      · decide
      · decide
      omega
    have h1 : d ≠ 1 := by intro e; subst d; revert hd; decide
    have h2 : d ≠ 2 := by intro e; subst d; revert hd; decide
    have h10 : d ≠ 10 := by intro e; subst d; revert outside; decide
    have h11 : d ≠ 11 := by intro e; subst d; revert outside; decide
    refine Eq.trans (b := z.get d) ?_ ((h.saved d hd).trans (called.kept d h1 h2 outside))
    simp only [restored, RegMap.get, RegMap.set, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h10, ite_eq_right h11]
  intro j hj
  rw [h.kept j (by omega) (by omega), saved, write, ite_eq_right (by omega)]
end

end M0.Runtime.Node.Name
