import M0.Boot.Relocate
import M0.Boot.RustExec

/-! Relocatable RV64 call pairs. Neither the AUIPC/JALR immediates nor
the addresses of the caller and callee are fixed in the execution rule.
The linker instance proves the exact target after clearing bit zero. -/
namespace M0.Mapped.Call
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Pair where
  hi : Row
  lo : Row

def upper (p : Pair) := p.hi.word.extractLsb' 12 20
def lower (p : Pair) := p.lo.word.extractLsb' 20 12

structure Valid (p : Pair) : Prop where
  highOp : p.hi.op.ast = .UTYPE (upper p, .Regidx 1, .AUIPC)
  lowOp : p.lo.op.ast = .JALR (lower p, .Regidx 1, .Regidx 1)
  highLen : p.hi.rvc = false
  lowLen : p.lo.rvc = false

def intermediate (p : Pair) (pc : Addr) :=
  pc + BitVec.signExtend 64 (upper p ++ 0#12)

def target (p : Pair) (pc : Addr) :=
  jumpPc (intermediate p pc + BitVec.signExtend 64 (lower p))

def rows (p : Pair) (pc : Addr) : Switch.Code := [(pc,p.hi), (pc + 4,p.lo)]

structure Placed (p : Pair) (pc callee : Addr) : Prop where
  code : CodeRange pc 8
  linked : target p pc = callee

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem invoke (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)
    {p : Pair} {pc callee : Addr} (hv : Valid p) (hp : Placed p pc callee) :
    path (GF := GF) cpu c pc (gprFile cpu r) (rows p pc) callee
      (gprFile cpu (r.set 1 (pc + 8))) := by
  let q := r.set 1 (intermediate p pc)
  have hi := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c pc (pc + 4) (upper p) 1 (by decide) r
  have lo := execSpecF_jalrImm (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (pc + 4)
    (pc + 8) (lower p) 1 1 (by decide) q
  rw [show q.get 1 = intermediate p pc by rfl,
      show jumpPc (intermediate p pc + BitVec.signExtend 64 (lower p)) = callee from hp.linked,
      show q.set 1 (pc + 8) = r.set 1 (pc + 8) from RegMap.set_set_same ..] at lo
  unfold rows
  refine stepAt (npc := pc+4) (pc' := pc+4) (P' := gprFile cpu q) hc ?_ ?_
    (hp.code.start (by decide)) ?_
  · rw [hv.highOp]; exact hi.frameL _
  · refine stepAt (npc := pc+8) (pc' := callee) hc ?_ (done cpu _ _ _)
      (hp.code.atOffset 4 rfl (by decide)) ?_
    · rw [hv.lowOp]; exact lo.frameL _
    · rw [MachCSL.Binary.Row.npc, hv.lowLen, BitVec.add_assoc]; rfl
  · rw [MachCSL.Binary.Row.npc, hv.highLen]; rfl

end M0.Mapped.Call
