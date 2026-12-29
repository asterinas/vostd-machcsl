import M0.Code.Move
import M0.Code.Advance
import M0.Boot.Call
import M0.Code.InitImage
import MachCSL.WpSmodeTail

/-! The linked early command-line callback returns a packed value for
any argument bytes. Its return address is computed by the caller. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def callbackRows (base : Addr) : Switch.Code :=
  rv_move% KA.initSnapshot (KA.commandLine [0] => base) [0, 3]

def packed : Addr := 0x80001

def parsed (r : RegMap) := (r.set 10 0x80000).set 10 packed

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem callback (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) {base : Addr} (loc : CodeRange base 10) :
    path (GF := GF) cpu c base (gprFile cpu r) (callbackRows base) (jumpPc (r.get 1))
      (gprFile cpu (parsed r)) := by
  have ha := execSpecF_lui (GF := GF) cpu (DFrac.own 1) c base (base+4) 0x80 10 (by decide) r
  have hb := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (base+4) (base+6) 1 10 10
    (by decide) (r.set 10 0x80000)
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (base+6)
    (base+8) 0#12 1 (parsed r)
  rw [show (parsed r).get 1 = r.get 1 by rfl, show BitVec.signExtend 64 0#12 = 0#64 by
    decide, BitVec.add_zero] at ht
  unfold callbackRows
  refine stepAt (pc' := base+4) (P' := gprFile cpu (r.set 10 0x80000)) hc (ha.frameL _) ?_
    (loc.start (by decide)) rfl
  refine stepAt (pc' := base+6) (P' := gprFile cpu (parsed r)) hc (hb.frameL _) ?_
    (loc.atOffset 4 rfl (by decide))
    (by change base + 4 + 2 = base + 6; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (ht.frameL _) (done cpu _ _ _) (loc.atOffset 6 rfl (by decide))
    (by change base + 6 + 2 = base + 8; rw [BitVec.add_assoc]; rfl)

def callPC := rv_pc% KA.cmdSlow [27]
def afterCall := rv_next% callPC [2]

def pair : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [(rv_pc% KA.cmdSlow [27])],
   rv_row% KA.initSnapshot [(rv_pc% KA.cmdSlow [28])]⟩

def parseRows := Call.rows pair callPC ++ callbackRows KA.commandLine

theorem parse (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap) :
    path (GF := GF) cpu c callPC (gprFile cpu r) parseRows afterCall
      (gprFile cpu (parsed (r.set 1 afterCall))) := by
  have hp : Call.Placed pair callPC KA.commandLine :=
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have h := callback cpu hc (r.set 1 (rv_next% callPC [2])) (base := KA.commandLine)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [show (r.set 1 (rv_next% callPC [2])).get 1 = (rv_next% callPC [2]) by rfl,
    show jumpPc (rv_next% callPC [2]) = afterCall by decide +kernel] at h
  exact (Call.invoke cpu hc r ⟨rfl,rfl,rfl,rfl⟩ hp).append h

end M0.Logger
