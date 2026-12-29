import M0.Runtime.Metadata.Claim.Spec
import M0.Boot.PostFdt.CompareExchange

/-! A checked inlined claim: LR.D.AQ, compare with the unused
sentinel, SC.D of x0 and a backward BNE on SC failure. The branch
displacement, register allocation and final compressed instruction
are properties of the decoded rows, not assumptions on execution. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris

set_option maxHeartbeats 2100000
set_option maxRecDepth 32768

structure Loop where
  pc : PAddr
  lr : Row
  check : Row
  sc : Row
  back : Row
  src : Reg
  old : Reg
  expected : Reg
  result : Reg
  off : BitVec 13
  oldNZ : old ≠ 0 := by decide
  tmpNZ : result ≠ 0 := by decide
  srcOld : src ≠ old := by decide
  srcTmp : src ≠ result := by decide
  expectedOld : expected ≠ old := by decide
  expectedTmp : expected ≠ result := by decide
  oldTmp : old ≠ result := by decide
  loadOp : lr.op.ast = .LOADRES (true,false,.Regidx src,8,.Regidx old) := by rfl
  storeOp : sc.op.ast = .STORECON (false,false,.Regidx 0,.Regidx src,8,.Regidx result) := by rfl
  branchOp : back.op.ast = .BTYPE (-12,.Regidx 0,.Regidx result,.BNE) := by rfl
  compareOp : (recover check.op).val = .simple (.branch .BNE old expected off) := by rfl
  loadNext : lr.npc pc = pc+4 := by decide +kernel
  checkNext : check.npc (pc+4) = pc+8 := by decide +kernel
  target : sc.npc (pc+8) + BitVec.signExtend 64 (-12#13) = pc := by decide +kernel
  aligned : (pc+4+off.signExtend 64).toNat % 2 = 0 := by decide +kernel
  fetchStart : CodeRange pc 4 := by decide +kernel
  fetchCheck : CodeRange (pc+4) 4 := by decide +kernel
  fetchStore : CodeRange (pc+8) 4 := by decide +kernel
  fetchBack : CodeRange (sc.npc (pc+8)) 4 := by decide +kernel

namespace Loop
variable (l : Loop)

def rows : Switch.Code :=
  [(l.pc,l.lr),(l.pc+4,l.check),(l.pc+8,l.sc),(l.sc.npc (l.pc+8),l.back)]

def exitPC := l.back.npc (l.sc.npc (l.pc+8))

def cas (va pa : PAddr) (v : va.toNat % 8 = 0) (p : pa.toNat % 8 = 0) : CAS where
  start := l.pc
  lr := l.lr
  middle := [(l.pc+4,l.check)]
  store := l.pc+8
  sc := l.sc
  back := l.back
  src := l.src
  old := l.old
  tmp := l.result
  off := -12
  va := va
  pa := pa
  width := 8
  payload := 0
  oldNZ := l.oldNZ
  tmpNZ := l.tmpNZ
  srcOld := l.srcOld
  srcTmp := l.srcTmp
  loadOp := l.loadOp
  storeOp := l.storeOp
  branchOp := l.branchOp
  target := l.target
  fetchStart := l.fetchStart
  fetchStore := l.fetchStore
  fetchBack := l.fetchBack
  valigned := v
  paligned := p

variable {va pa : PAddr} {s : State}

theorem compare (r : RegMap) (expected : r.get l.expected = -1)
    (v : va.toNat % 8 = 0) (p : pa.toNat % 8 = 0) :
    (l.cas va pa v p).compareOK r (-1) 0 := by
  intro x y
  let a := ((r.set l.old x).set l.result y).set l.old (-1)
  have hit : a.get l.old = -1 := by
    rw [RegMap.get_ne _ _ l.oldNZ]
    exact RegMap.set_same ..
  have eq : a.get l.expected = -1 := by
    simp only [a,RegMap.get,RegMap.set_other _ _ _ _ l.expectedOld,
      RegMap.set_other _ _ _ _ l.expectedTmp]
    exact expected
  have middle : Mapped.run (l.pc+4) ⟨a,[]⟩ [(l.pc+4,l.check)] =
      some (l.pc+8,⟨a,[]⟩) := by
    have ok : l.pc+4 = l.pc+4 ∧ CodeRange (l.pc+4) 4 := ⟨rfl,l.fetchCheck⟩
    have valid : l.old ≠ 0 ∧ (l.pc+4+l.off.signExtend 64).toNat % 2 = 0 :=
      ⟨l.oldNZ,l.aligned⟩
    rw [Mapped.run,withWord_eq,ite_eq_left ok,l.compareOp,Action.compute,computeSimple,
      ite_eq_left valid,withWord_eq,withWord_eq,hit,eq,l.checkNext]
    rfl
  have same : a = (r.set l.old (-1)).set l.result y := by
    unfold a
    rw [RegMap.set_comm _ _ _ _ _ (Ne.symm l.oldTmp),RegMap.set_set_same]
  have yes := middle.trans (congrArg (fun q => some (l.pc+8,(⟨q,[]⟩ : Block.State))) same)
  have ready : (l.cas va pa v p).ready 0 y = y := ite_eq_right (Ne.symm l.tmpNZ)
  rw [ready]
  change Mapped.run (l.lr.npc l.pc) ⟨a,[]⟩ [(l.pc+4,l.check)] = _
  rw [l.loadNext]
  exact yes

theorem machine [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    (dyn : Dynamic cpu cfg K va pa) (address : s.regs.get l.src = va)
    (expected : s.regs.get l.expected = -1) (word : Report.Word s.mem pa 8 (-1)) :
    Binary.path phys K cpu cfg l.pc (s.own cpu) l.rows l.exitPC
      ((State.mk ((s.regs.set l.old (-1)).set l.result 0) (put pa 8 0 s.mem)).own cpu) := by
  let e := l.cas va pa dyn.aligned dyn.physical
  have provided : e.provided s.regs 0 := .inr ⟨Ne.symm l.oldNZ,rfl⟩
  have path := e.run s.regs (-1) 0 cpu cfg hc access dyn.ram dyn.load dyn.store
    address (l.compare s.regs expected _ _) provided
  apply Atomic.Update.liftWord (write_ok word 0)
  exact path

end Loop
end M0.Runtime.Metadata.Claim
