import M0.Boot.Relocate
import MachCSL.WpAluFile

/-! Linker relaxation left an AUIPC/ADDI pair. Read both immediates
from the verified instruction words. The two instructions may also
straddle a cutpoint, as they do just after the paging switch. -/
namespace M0.Mapped.AddressPair
open MachCSL LeanRV64D Iris Iris.BI M0.Bare

set_option maxHeartbeats 2000000

structure Pair where
  hi : Row
  lo : Row

def upper (p : Pair) := p.hi.word.extractLsb' 12 20
def lower (p : Pair) := p.lo.word.extractLsb' 20 12

structure Valid (p : Pair) (d : Reg) : Prop where
  highOp : p.hi.op.ast = .UTYPE (upper p, .Regidx d, .AUIPC)
  lowOp : p.lo.op.ast = .ITYPE (lower p, .Regidx d, .Regidx d, .ADDI)
  highLen : p.hi.rvc = false
  lowLen : p.lo.rvc = false
  nz : d ≠ 0

def intermediate (p : Pair) (pc : Addr) :=
  pc + BitVec.signExtend 64 (upper p ++ 0#12)
def target (p : Pair) (pc : Addr) := intermediate p pc + BitVec.signExtend 64 (lower p)
def rows (p : Pair) (pc : Addr) : Switch.Code := [(pc,p.hi), (pc+4,p.lo)]

structure Placed (p : Pair) (pc dest : Addr) : Prop where
  code : CodeRange pc 8
  linked : target p pc = dest

variable [platform : Board] [BootWindow]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
  {p : Pair} {pc dest : Addr} {d : Reg} (hv : Valid p d) (hp : Placed p pc dest)

include hc hv hp

theorem complete (r : RegMap) (h : r.get d = intermediate p pc) :
    path (GF := GF) cpu c (pc+4) (gprFile cpu r) [(pc+4,p.lo)] (pc+8)
      (gprFile cpu (r.set d dest)) := by
  have lo := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (pc+4) (pc+8)
    (lower p) d d hv.nz r
  rw [h, show intermediate p pc + BitVec.signExtend 64 (lower p) = dest from hp.linked] at lo
  refine stepAt (npc := pc+8) hc ?_ (done cpu _ _ _) (hp.code.atOffset 4 rfl (by decide)) ?_
  · rw [hv.lowOp]; exact lo.frameL _
  · rw [MachCSL.Binary.Row.npc, hv.lowLen, BitVec.add_assoc]; rfl

theorem materialize (r : RegMap) :
    path (GF := GF) cpu c pc (gprFile cpu r) (rows p pc) (pc+8)
      (gprFile cpu (r.set d dest)) := by
  have hi := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c pc (pc+4) (upper p) d hv.nz r
  have h := complete cpu hc hv hp (r.set d (intermediate p pc))
    (by rw [RegMap.get_ne _ _ hv.nz, RegMap.set_same])
  rw [RegMap.set_set_same] at h
  unfold rows
  refine stepAt (npc := pc+4) hc ?_ h (hp.code.start (by decide)) ?_
  · rw [hv.highOp]; exact hi.frameL _
  · rw [MachCSL.Binary.Row.npc, hv.highLen]; rfl

end M0.Mapped.AddressPair
