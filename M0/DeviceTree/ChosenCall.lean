import M0.Code.Advance
import M0.Runtime.OnceBoot
import M0.Runtime.Early.EarlyRoute
import M0.Boot.PostFdt.PostFdtBoot
import MachCSL.URunRW

/-! Recheck the published status with an acquire fence and enter
Fdt::chosen with the output buffer and the published FDT as arguments. -/

namespace M0.Runtime.Chosen
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def caller := rv_pc% KA.infoSlow [49]
def returnPC := rv_pc% KA.infoSlow [67]
def code := Early.code Early.callSites

def pcs := Reset.postPCs ++ code.map Prod.fst

theorem count : pcs.length = 456 ∧ pcs.Nodup := by decide +kernel

private def state (r : RegMap) : Early.State :=
  ⟨r, [⟨oncePA, 4, nthByte (n := 4) 2⟩]⟩

def regs (pa : PAddr) (r : RegMap) : RegMap :=
  let r := Early.startRegsAt pa r
  let r := ((r.set 10 (PcRel.upper caller (KA.deviceTree + 0x38))).set 10 2).set 12 2
  let r := (r.set 19 (applyWord (· + ·) 0 pa)).set 10 (KA.sp - 0x3180)
  let r := ((r.set 11 0x3000).set 11 0x3080).set 22 (KA.sp - 0x110)
  let r := ((r.set 18 (KA.sp - 0x180)).set 11 (PcRel.upper (rv_next% caller [11]) KA.deviceTree)).set 11 KA.deviceTree
  let r := ((r.set 10 0x3000).set 10 0x3080).set 10 (KA.sp - 0x110)
  (r.set 1 (PcRel.upper (rv_next% caller [16]) KA.chosen)).set 1 returnPC

private theorem run (pa : PAddr) (r : RegMap) :
    Early.run caller (state (Early.startRegsAt pa r)) Early.callSites kernelWindow =
      some (KA.chosen, state (regs pa r)) := by
  kernel_rfl

structure Args (pa : PAddr) (r : RegMap) : Prop where
  stack : r.get 2 = KA.sp - 0x3190
  out : r.get 10 = KA.sp - 0x110
  tree : r.get 11 = KA.deviceTree
  saved : r.get 19 = pa
  link : r.get 1 = returnPC
  gp : bootGP r
  info : r.get 8 = KA.earlyInfo
  flag : r.get 9 = KA.earlyInfo + 0x3070
  temp : r.get 18 = KA.sp - 0x180
  buffer : r.get 22 = KA.sp - 0x110

private theorem args (pa : PAddr) (r : RegMap) (gp : bootGP r) : Args pa (regs pa r) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, gp, rfl, rfl, rfl, rfl⟩
  change applyWord (· + ·) 0 pa = pa
  simp [applyWord_eq]

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem own (cpu : CPU) (r : RegMap) :
    Early.State.own (GF := GF) cpu (state r) ⊣⊢ iprop(gprFile cpu r ∗ status oncePA 2) := by
  simp only [state, Early.State.own, Early.owns, Early.Span.own]
  rw [show Early.block (GF := GF) oncePA 4 (nthByte (n := 4) 2) = status oncePA 2 by rfl]
  constructor
  · iintro ⟨Hr, Hx, _⟩
    iframe Hr
    iexact Hx
  · iintro ⟨Hr, Hx⟩
    iframe Hr
    isplitl [Hx]
    · iexact Hx
    iempintro

theorem invoke [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (pa : PAddr) (r : RegMap) (h : Early.readyAt pa r ∧ bootGP r) :
    path (GF := GF) cpu c caller iprop(gprFile cpu r ∗ status oncePA 2) code KA.chosen
      iprop(∃ q, ⌜Args pa q ∧ q = regs pa r⌝ ∗ gprFile cpu q ∗ status oncePA 2) := by
  have check := run pa r
  rw [Early.startRegsAt_eq pa r h.1] at check
  have hp := Early.run_pathIn BootWindow.covered cpu c hc _ _ _ _ _ check
  refine hp.consequence (own ..).2 ?_
  iintro H
  iexists (regs pa r)
  isplit
  · ipureintro
    exact ⟨args pa r h.2, rfl⟩
  iapply (own ..).1 $$ H

end M0.Runtime.Chosen
