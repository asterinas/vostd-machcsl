import M0.Boot.Call
import M0.Code.InitImage
import MachCSL.Tactic.Relocate
import MachCSL.WpSmodeTail

/-! The linked early command-line callback returns a fixed pair for
any argument bytes. Its return address is computed by the caller. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def callbackRows (base : Addr) : Switch.Code :=
  rv_reloc% KA.initSnapshot (KA.commandLine => base) [0, 6]

def parsed (r : RegMap) := (r.set 10 1).set 11 8

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem callback (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) {base : Addr} (loc : CodeRange base 8) :
    path (GF := GF) cpu c base (gprFile cpu r) (callbackRows base) (jumpPc (r.get 1))
      (gprFile cpu (parsed r)) := by
  have ha := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c base (base+2) 1 10 0 (by decide) r
  have hb := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (base+2) (base+4) 8 11 0
    (by decide) (r.set 10 1)
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (base+4)
    (base+6) 0#12 1 (parsed r)
  rw [show (parsed r).get 1 = r.get 1 by rfl, show BitVec.signExtend 64 0#12 = 0#64 by
    decide, BitVec.add_zero] at ht
  unfold callbackRows
  refine stepAt (pc' := base+2) (P' := gprFile cpu (r.set 10 1)) hc (ha.frameL _) ?_
    (loc.start (by decide)) rfl
  refine stepAt (pc' := base+4) (P' := gprFile cpu (parsed r)) hc (hb.frameL _) ?_
    (loc.atOffset 2 rfl (by decide))
    (by change base + 2 + 2 = base + 4; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (ht.frameL _) (done cpu _ _ _) (loc.atOffset 4 rfl (by decide))
    (by change base + 4 + 2 = base + 6; rw [BitVec.add_assoc]; rfl)

def callPC := KA.ostdInit + 0x38
def afterCall := KA.ostdInit + 0x40

def pair : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [KA.ostdInit + 0x38],
   rv_row% KA.initSnapshot [KA.ostdInit + 0x3c]⟩

def parseRows := Call.rows pair callPC ++ callbackRows KA.commandLine

theorem parse (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap) :
    path (GF := GF) cpu c callPC (gprFile cpu r) parseRows afterCall
      (gprFile cpu (parsed (r.set 1 afterCall))) := by
  have hp : Call.Placed pair callPC KA.commandLine :=
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have h := callback cpu hc (r.set 1 (callPC+8)) (base := KA.commandLine)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [show (r.set 1 (callPC + 8)).get 1 = callPC + 8 by rfl,
    show jumpPc (callPC + 8) = afterCall by decide +kernel] at h
  exact (Call.invoke cpu hc r ⟨rfl,rfl,rfl,rfl⟩ hp).append h

end M0.Logger
