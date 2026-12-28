import MachCSL.WpBlockLRSC
import M0.Boot.PostFdt.PostFdtBlock
import M0.Boot.PostFdt.PostFdtBase
import M0.Boot.PostFdt.PostFdtRetry

/-! An LR/SC zero-to-one transition at either hardware width.
The payload can be computed in the SC result register or supplied
in a separate live register. Each failed SC retries the load. -/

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
  width : Nat := 4
  supported : width = 4 ∨ width = 8 := by decide
  payload : Reg := tmp
  oldNZ : old ≠ 0 := by decide
  tmpNZ : tmp ≠ 0 := by decide
  srcOld : src ≠ old := by decide
  srcTmp : src ≠ tmp := by decide
  loadOp : lr.op.ast = .LOADRES (true, false, .Regidx src, width, .Regidx old) := by rfl
  storeOp : sc.op.ast = .STORECON (false, false, .Regidx payload, .Regidx src, width, .Regidx tmp) := by rfl
  branchOp : back.op.ast = .BTYPE (off, .Regidx 0, .Regidx tmp, .BNE) := by rfl
  target : sc.npc store + BitVec.signExtend 64 off = start := by decide +kernel
  fetchStart : CodeRange start 4 := by decide +kernel
  fetchStore : CodeRange store 4 := by decide +kernel
  fetchBack : CodeRange (sc.npc store) 4 := by decide +kernel
  range : 0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa :=
    by decide +kernel
  ram : kernelWindow.contains pa width := by decide +kernel
  valigned : va.toNat % width = 0 := by decide +kernel
  paligned : pa.toNat % width = 0 := by decide +kernel

namespace Exchange

variable (e : Exchange) (r : RegMap)

def regs (x y : Addr) := (r.set e.old x).set e.tmp y

def beforeBranch (ok : Bool) := e.regs r 0 (if ok then 0 else 1)

def body : Switch.Code :=
  (e.start, e.lr) :: (e.middle ++ [(e.store, e.sc)])

def code : Switch.Code := e.body ++ [(e.sc.npc e.store, e.back)]

def ready (y : Addr) : Addr := if e.payload = e.tmp then 1 else y

def supplied : Prop := e.payload = e.tmp ∨ (e.payload ≠ e.old ∧ r.get e.payload = 1)

def midOK : Prop :=
  ∀ x y, run (e.lr.npc e.start) ⟨(e.regs r x y).set e.old 0, []⟩ e.middle =
    some (e.store, ⟨e.regs r 0 (e.ready y), []⟩)

theorem src_value (hs : r.get e.src = e.va) (x y : Addr) :
    (e.regs r x y).get e.src = e.va := by
  simp only [regs, RegMap.get, RegMap.set_other _ _ _ _ e.srcTmp,
    RegMap.set_other _ _ _ _ e.srcOld]
  exact hs

theorem tmp_value (x y : Addr) : (e.regs r x y).get e.tmp = y := by
  rw [RegMap.get_ne _ _ e.tmpNZ, regs, RegMap.set_same]

theorem operand (h : e.supplied r) (y : Addr) :
    (e.regs r 0 (e.ready y)).get e.payload = 1 := by
  by_cases he : e.payload = e.tmp
  · rw [he, e.tmp_value, ready, ite_eq_left he]
  obtain ⟨hne,ho⟩ := h.resolve_left he
  simp only [regs, RegMap.get, RegMap.set_other _ _ _ _ he,
    RegMap.set_other _ _ _ _ hne]
  exact ho

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def slot (v : BitVec (8 * e.width)) : IProp GF :=
  bytesPointsTo e.pa e.width (DFrac.own 1) v

def inv (cpu : CPU) : IProp GF := iprop%
  ∃ x y : Addr, gprFile cpu (e.regs r x y) ∗ e.slot 0

def outcome (cpu : CPU) (ok : Bool) : IProp GF := iprop%
  gprFile cpu (e.beforeBranch r ok) ∗ e.slot (if ok then 1 else 0)

theorem iteration [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (hs : r.get e.src = e.va) (hm : e.midOK r) (hv : e.supplied r) (x y : Addr) :
    path (GF := GF) cpu c e.start iprop(gprFile cpu (e.regs r x y) ∗ e.slot 0)
      e.body (e.sc.npc e.store) iprop(∃ ok : Bool, e.outcome r cpu ok) := by
  have hl := execSpecF_lr_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    e.start (e.lr.npc e.start) e.old e.src e.oldNZ (e.regs r x y) e.width e.supported e.pa 0
    (by rw [e.src_value r hs]; exact e.valigned) (BootWindow.ram e.ram) e.paligned
    (by rw [e.src_value r hs]; exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)) e.range)
  have hw := execSpecF_scMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    e.store (e.sc.npc e.store) e.tmp e.src e.payload e.tmpNZ (e.regs r 0 (e.ready y)) e.width e.supported e.pa 0
    (by rw [e.src_value r hs]; exact e.valigned) (BootWindow.ram e.ram) e.paligned
    (by rw [e.src_value r hs]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))) e.range)
  have hz : BitVec.signExtend 64 (0 : BitVec (8 * e.width)) = (0 : Addr) := by
    rcases e.supported with h | h <;> rw [h] <;> rfl
  have h1 : BitVec.extractLsb' 0 (8 * e.width) (1 : Addr) = (1 : BitVec (8 * e.width)) := by
    rcases e.supported with h | h <;> rw [h] <;> rfl
  rw [← e.loadOp, hz] at hl
  have hr (ok : Bool) : (e.regs r 0 (e.ready y)).set e.tmp (if ok then 0 else 1) =
      e.beforeBranch r ok := by
    rw [regs, RegMap.set_set_same]; rfl
  simp only [← e.storeOp, e.operand r hv, hr, h1] at hw
  have hm' := certify cpu c hc _ _ _ _ _ (hm x y)
  have hmid : path (GF := GF) cpu c (e.lr.npc e.start)
      (gprFile cpu ((e.regs r x y).set e.old 0)) e.middle e.store
      (gprFile cpu (e.regs r 0 (e.ready y))) := by
    refine hm'.consequence ?_ ?_
    · unfold Block.State.own
      rw [Block.cells]
      iintro H; iframe H
    · unfold Block.State.own
      iintro ⟨H, _⟩; iexact H
  unfold body
  refine step hc hl ?_ (e.fetchStart.start (by decide))
  refine (hmid.frame (e.slot 0)).append ?_
  exact step hc hw (done cpu _ _ _) (e.fetchStore.start (by decide))

theorem branch (cpu : CPU) (c : MConf) (ok : Bool) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      e.back.op.ast (e.sc.npc e.store) (e.back.npc (e.sc.npc e.store))
      (if ok then e.back.npc (e.sc.npc e.store) else e.start)
      iprop(T cpu ∗ e.outcome r cpu ok)
      iprop(T cpu ∗ (if ok then e.outcome r cpu true else e.inv r cpu)) := by
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (e.sc.npc e.store)
    (e.back.npc (e.sc.npc e.store)) e.off e.tmp 0 e.tmpNZ .BNE (e.beforeBranch r ok)
    (by rw [e.target]; exact e.fetchStart.aligned)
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
  · exact (hb.frame (e.slot 1)).frameL _

theorem acquire [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (hs : r.get e.src = e.va) (hm : e.midOK r) (hv : e.supplied r := by left; rfl) :
    path (GF := GF) cpu c e.start iprop(gprFile cpu r ∗ e.slot 0)
      e.code (e.back.npc (e.sc.npc e.store))
      iprop(gprFile cpu (e.regs r 0 0) ∗ e.slot 1) := by
  have hb : path (GF := GF) cpu c e.start (e.inv r cpu) e.body
      (e.sc.npc e.store) iprop(∃ ok : Bool, e.outcome r cpu ok) := by
    intro img h
    unfold inv
    iintro ⟨Hw, Hc, Hclk, Hp, HT, ⟨%x, %y, H⟩, HΦ⟩
    iapply (e.iteration r cpu c hc hs hm hv x y img h)
    iframe Hw Hc Hclk Hp HT H HΦ
  have hr := retry (i := e.back) (Q := e.outcome r cpu true)
    hc hb (e.branch r cpu c) (e.fetchBack.start (by decide))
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
