import M0.Boot.Relocate
import M0.Code.InitImage
import MachCSL.Tactic.Relocate
import MachCSL.WpSmodeCsr
import MachCSL.WpSmodeCtl
import MachCSL.WpAluFile

/-! Read sstatus at the start of the per-CPU initialization sequence.
The mapped boot configuration proves that supervisor interrupts are
disabled. No assumptions on the remaining bits are needed here. -/
namespace M0.CpuLocal
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def testAt (pc : Addr) : Switch.Code :=
  rv_reloc% KA.initSnapshot (KA.ostdInit + 0x98 => pc) [0, 8]

theorem disabled (v : Addr) (h : BitVec.extractLsb' 1 1 v = 0#1) :
    v &&& 2#64 = 0#64 := by
  have h1 := congrArg (fun x : BitVec 1 => x.getLsbD 0) h
  simp at h1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  change (v.getLsbD i && Nat.testBit (2^1) i) = false
  rw [Nat.testBit_two_pow]
  by_cases e : i = 1
  · subst i; simp [h1]
  simp [Ne.symm e]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem interrupt (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) {pc : Addr} (loc : CodeRange pc 10) :
    path (GF := GF) cpu c pc (gprFile cpu r) (testAt pc) (pc+8)
      (gprFile cpu (r.set 10 0)) := by
  let a := r.set 10 (lowerMstatus c.mstatus)
  have h := execSpecF_csrr_sstatus (GF := GF) cpu (DFrac.own 1) c false hc.hok.1
    pc (pc+4) 10 (by decide) r
  have h1 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (pc+4) (pc+6) 2#12
    10 10 (by decide) a
  have hz := disabled (lowerMstatus c.mstatus) (by
    rw [lower_mstatus_sie]; exact hc.hok.phys.2.1.1)
  rw [show a.get 10 = lowerMstatus c.mstatus by rfl, show BitVec.signExtend 64 2#12 = 2#64 by
    decide, hz, show a.set 10 0#64 = r.set 10 0 from RegMap.set_set_same ..] at h1
  have h2 := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (pc+6) (pc+8)
    0x1e 10 0 (by decide) .BNE (r.set 10 0) (by have := loc.aligned; simp; omega)
  rw [show bcond .BNE ((r.set 10 0).get 10) ((r.set 10 0).get 0) = false by rfl,
    ite_eq_right (by decide)] at h2
  unfold testAt
  refine stepAt (P' := gprFile cpu a) hc (h.frameL _) ?_ (loc.start (by decide)) rfl
  refine stepAt (P' := gprFile cpu (r.set 10 0)) hc (h1.frameL _) ?_
    (loc.atOffset 4 rfl (by decide))
    (by change pc + 4 + 2 = pc + 6; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (h2.frameL _) (done cpu _ _ _) (loc.atOffset 6 rfl (by decide))
    (by change pc + 6 + 2 = pc + 8; rw [BitVec.add_assoc]; rfl)

end M0.CpuLocal
