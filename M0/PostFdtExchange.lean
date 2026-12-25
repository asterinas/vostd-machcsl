import MachCSL.WpBlockLRSC
import M0.PostFdtBlock
import M0.PostFdtBase
import M0.PostFdtRetry

/-! The two Rust Once loops differ in register choices and in compressed
instructions. In each case LR reads a zero status word, the middle block
builds one, SC reports a Boolean and the final BNE retries on failure. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure Exchange where
  start : Addr
  lr : Row
  middle : Switch.Code
  store : Addr
  sc : Row
  back : Row
  src : Reg
  old : Reg
  tmp : Reg
  off : BitVec 13
  va : Addr
  pa : Addr
  oldNZ : old ≠ 0 := by decide
  tmpNZ : tmp ≠ 0 := by decide
  srcOld : src ≠ old := by decide
  srcTmp : src ≠ tmp := by decide
  loadOp : lr.op.ast = .LOADRES (true, false, .Regidx src, 4, .Regidx old) := by rfl
  storeOp : sc.op.ast = .STORECON (false, false, .Regidx tmp, .Regidx src, 4, .Regidx tmp) := by rfl
  branchOp : back.op.ast = .BTYPE (off, .Regidx 0, .Regidx tmp, .BNE) := by rfl
  target : sc.npc store + BitVec.signExtend 64 off = start := by decide +kernel
  fetchStart : fetchOK start := by decide +kernel
  fetchStore : fetchOK store := by decide +kernel
  fetchBack : fetchOK (sc.npc store) := by decide +kernel
  range : 0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa :=
    by decide +kernel
  ram : inRam pa 4 := by decide +kernel
  valigned : va.toNat % 4 = 0 := by decide +kernel
  paligned : pa.toNat % 4 = 0 := by decide +kernel

namespace Exchange

variable (e : Exchange) (r : RegMap)

def regs (x y : Addr) := (r.set e.old x).set e.tmp y

def beforeBranch (ok : Bool) := e.regs r 0 (if ok then 0 else 1)

def body : Switch.Code :=
  (e.start, e.lr) :: (e.middle ++ [(e.store, e.sc)])

def code : Switch.Code := e.body ++ [(e.sc.npc e.store, e.back)]

def midOK : Prop :=
  ∀ x y, run (e.lr.npc e.start) ⟨(e.regs r x y).set e.old 0, []⟩ e.middle =
    some (e.store, ⟨e.regs r 0 1, []⟩)

theorem src_value (hs : r.get e.src = e.va) (x y : Addr) :
    (e.regs r x y).get e.src = e.va := by
  simp only [regs, RegMap.get, RegMap.set_other _ _ _ _ e.srcTmp,
    RegMap.set_other _ _ _ _ e.srcOld]
  exact hs

theorem tmp_value (x y : Addr) : (e.regs r x y).get e.tmp = y := by
  rw [RegMap.get_ne _ _ e.tmpNZ, regs, RegMap.set_same]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def inv (cpu : CPU) : IProp GF := iprop%
  ∃ x y : Addr, gprFile cpu (e.regs r x y) ∗ status e.pa 0

def outcome (cpu : CPU) (ok : Bool) : IProp GF := iprop%
  gprFile cpu (e.beforeBranch r ok) ∗ status e.pa (if ok then 1 else 0)

theorem iteration (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (hs : r.get e.src = e.va) (hm : e.midOK r) (x y : Addr) :
    path (GF := GF) cpu c e.start iprop(gprFile cpu (e.regs r x y) ∗ status e.pa 0)
      e.body (e.sc.npc e.store) iprop(∃ ok : Bool, e.outcome r cpu ok) := by
  have hl := execSpecF_lr_w_aqMapped cpu c false 0x80201 hc.hok (T cpu) (token cpu)
    e.start (e.lr.npc e.start) e.old e.src e.oldNZ (e.regs r x y) e.pa 0
    (by rw [e.src_value r hs]; exact e.valigned) e.ram e.paligned
    (by rw [e.src_value r hs]; exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)) e.range)
  have hw := execSpecF_sc_wMapped cpu c false 0x80201 hc.hok (T cpu) (token cpu)
    e.store (e.sc.npc e.store) e.tmp e.src e.tmp e.tmpNZ (e.regs r 0 1) e.pa 0
    (by rw [e.src_value r hs]; exact e.valigned) e.ram e.paligned
    (by rw [e.src_value r hs]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))) e.range)
  rw [← e.loadOp, show BitVec.signExtend 64 (0 : BitVec 32) = (0 : Addr) by rfl] at hl
  have hr (ok : Bool) : (e.regs r 0 1).set e.tmp (if ok then 0 else 1) =
      e.beforeBranch r ok := by
    rw [regs, RegMap.set_set_same]; rfl
  simp only [← e.storeOp, e.tmp_value r, hr,
    show BitVec.extractLsb' 0 32 (1 : Addr) = (1 : BitVec 32) by rfl] at hw
  have hm' := certify cpu c hc _ _ _ _ _ (hm x y)
  have hmid : path (GF := GF) cpu c (e.lr.npc e.start)
      (gprFile cpu ((e.regs r x y).set e.old 0)) e.middle e.store
      (gprFile cpu (e.regs r 0 1)) := by
    refine hm'.consequence ?_ ?_
    · unfold Block.State.own
      rw [Block.cells]
      iintro H; iframe H
    · unfold Block.State.own
      iintro ⟨H, _⟩; iexact H
  unfold body
  refine step hc hl ?_ e.fetchStart
  refine (hmid.frame (status e.pa 0)).append ?_
  exact step hc hw (done cpu _ _ _) e.fetchStore

theorem branch (cpu : CPU) (c : MConf) (ok : Bool) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      e.back.op.ast (e.sc.npc e.store) (e.back.npc (e.sc.npc e.store))
      (if ok then e.back.npc (e.sc.npc e.store) else e.start)
      iprop(T cpu ∗ e.outcome r cpu ok)
      iprop(T cpu ∗ (if ok then e.outcome r cpu true else e.inv r cpu)) := by
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (e.sc.npc e.store)
    (e.back.npc (e.sc.npc e.store)) e.off e.tmp 0 e.tmpNZ .BNE (e.beforeBranch r ok)
    (by rw [e.target]; exact e.fetchStart.2.1)
  rw [← e.branchOp, e.target, beforeBranch, e.tmp_value, show ∀ q : RegMap, q.get 0 = 0 by intro; rfl] at hb
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [show bcond .BNE 1 0 = true by rfl, ite_eq_left rfl] at hb
    intro Φ
    unfold outcome beforeBranch
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hc, Hp, Hn, ⟨HT, Hr, Hw⟩, HΦ⟩
    iapply (hb Φ)
    iframe Hc Hp Hn Hr
    inext
    iintro Hc Hp Hn Hr
    iapply HΦ $$ Hc Hp Hn [HT Hr Hw]
    iframe HT
    unfold inv
    iexists 0, 1
    iframe Hr Hw
  · exact (hb.frame (status e.pa 1)).frameL _

theorem acquire (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (hs : r.get e.src = e.va) (hm : e.midOK r) :
    path (GF := GF) cpu c e.start iprop(gprFile cpu r ∗ status e.pa 0)
      e.code (e.back.npc (e.sc.npc e.store))
      iprop(gprFile cpu (e.regs r 0 0) ∗ status e.pa 1) := by
  have hb : path (GF := GF) cpu c e.start (e.inv r cpu) e.body
      (e.sc.npc e.store) iprop(∃ ok : Bool, e.outcome r cpu ok) := by
    intro img h
    unfold inv
    iintro ⟨Hw, Hc, Hclk, Hp, HT, ⟨%x, %y, H⟩, HΦ⟩
    iapply (e.iteration r cpu c hc hs hm x y img h)
    iframe Hw Hc Hclk Hp HT H HΦ
  have hr := retry (i := e.back) (Q := e.outcome r cpu true)
    hc hb (e.branch r cpu c) e.fetchBack
  refine hr.consequence ?_ ?_
  · unfold inv
    iintro H
    iexists (r e.old), (r e.tmp)
    rw [regs, RegMap.set_self, RegMap.set_self]
    iexact H
  · unfold outcome beforeBranch
    simp only [↓reduceIte]
    iintro H; iexact H

end Exchange
end M0.Rust.PostFdt
