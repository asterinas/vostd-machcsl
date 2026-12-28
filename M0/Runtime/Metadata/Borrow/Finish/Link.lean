import M0.Runtime.Metadata.Borrow.Finish.Proof
import M0.Runtime.Metadata.Borrow.Walk.LevelTwo

/-! Resolve the final BEQ using the live cursor and page limit. Reload
the last frame's own spill slots and return to its parent. -/
namespace M0.Runtime.Metadata.Borrow.Finish
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {u s t v : State} {r : RegMap}

private theorem savedSlots {xs : Saves} {q : RegMap} {m n : Memory}
    (slots : CanStore m (assignments q xs))
    (saved : ∀ x ∈ assignments q xs, Report.Word n (physical x.1) 8 x.2) :
    ∀ i ∈ xs, PadIntegral.Read imageBank n (q.get 2 + i.2.signExtend 64) 8 (q.get i.1) := by
  intro i hi
  have entry : (q.get 2 + i.2.signExtend 64, q.get i.1) ∈ assignments q xs := by
    unfold assignments
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have word := saved _ entry
  have ok := (slots _ (List.mem_map_of_mem entry)).1
  exact And.intro ok word

private theorem savedPushed (before : Walk.Ready s) (prologue : Walk.Post s t) :
    ∀ i ∈ Walk.callee, PadIntegral.Read imageBank t.mem
      ((Walk.pushed s.regs).get 2 + i.2.signExtend 64) 8 (s.regs.get i.1) := by
  intro i hi
  have h := savedSlots (xs := Walk.callee) (q := Walk.pushed s.regs)
    before.slots prologue.saved i hi
  have nz : i.1 ≠ 2 := (show ∀ x ∈ Walk.callee, x.1 ≠ 2 by decide +kernel) i hi
  have eq : (Walk.pushed s.regs).get i.1 = s.regs.get i.1 := by
    simp only [Walk.pushed,RegMap.get,RegMap.set,ite_eq_right nz]
  rw [eq] at h
  exact h

theorem ready (before : Walk.Ready s) (prologue : Walk.Post s t)
    (sp : v.regs.get 2 = s.regs.get 2 + (-96)) (mem : v.mem = t.mem) : Ready s.regs v := by
  refine ⟨sp,?_⟩
  rw [mem,sp]
  exact savedPushed before prologue

theorem last (second : Dive.Second u s) (walk : Walk.Post s t) :
    Skip.ReadyAt true imageBank (Walk.atLast t) 0 ∧
    Skip.address (Walk.atLast t) = KA.bootL2+0xff8 := by
  obtain ⟨pos,stop,_,_⟩ := Walk.lastCursor second walk
  refine ⟨⟨?_,?_,by decide +kernel,?_⟩,?_⟩
  · rw [pos]; decide +kernel
  · rw [Walk.keepLast,walk.regs]; rfl
  · rw [pos,stop]; decide +kernel
  rw [Skip.address,pos]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready r s) :
    (contract (GF := GF) cpu r s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromLast (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (check : Skip.ReadyAt true imageBank v 0)
    {pa pc : PAddr} (addr : Skip.address v = pa) (ok : Ready r (Skip.advance v 0))
    (target : jumpPc (r.get 1) = pc) :
    let pte := bytesPointsTo pa 8 (DFrac.own 1) 0
    path (GF := GF) cpu cfg Walk.loadPC iprop(v.own cpu ∗ pte)
      (Skip.rows ++ rows) pc
      iprop((∃ z : State, ⌜Post r (Skip.advance v 0) z⌝ ∗ z.own cpu) ∗ pte) := by
  have finish := Skip.validAt cpu hc bank check
  simp only [Binary.Contract.Valid,Skip.contract,ite_true,addr] at finish
  have ret := valid cpu hc bank ok
  simp only [Binary.Contract.Valid,contract,target] at ret
  exact finish.append (ret.frame _)

end M0.Runtime.Metadata.Borrow.Finish
