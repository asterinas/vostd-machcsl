import MachCSL.Binary.Function
import M0.Boot.Paging.MappedAddr

/-! Composable supervisor paths on the high bootstrap mapping. The
physical code check is deliberately separate from execution. In particular,
a branch can change the PC only by proving its Sail execution rule. -/

namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 1200000

abbrev codeOK := MachCSL.Binary.codeOK phys
theorem codeOK_append (img : Image) (xs ys : Switch.Code) :
    codeOK img (xs ++ ys) = (codeOK img xs && codeOK img ys) :=
  MachCSL.Binary.codeOK_append phys img xs ys

variable [platform : Board]

def fetchOK (pc : Addr) : Prop :=
  inRam (phys pc) 4 ∧ pc.toNat % 2 = 0 ∧ (phys pc).toNat % 4 = pc.toNat % 4 ∧
  0xffffffff80200000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0xffffffff80400000

instance (pc : Addr) : Decidable (fetchOK pc) := by unfold fetchOK; infer_instance

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

abbrev windows := MachCSL.Binary.windows (GF := GF) phys
theorem windows_append (img : Image) (xs ys : Switch.Code) :
    windows (GF := GF) img (xs ++ ys) ⊢ windows img xs ∗ windows img ys :=
  MachCSL.Binary.windows_append phys img xs ys

variable [CurCtx]

def resumeAt (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) : IProp GF :=
  iprop(confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    T cpu -∗ P -∗ wpLoop cpu)

def path (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) (code : Switch.Code)
    (pf : Addr) (Q : IProp GF) : Prop :=
  ∀ img : Image, codeOK img code = true →
    windows img code ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    T cpu ∗ P ∗ resumeAt cpu c pf Q ⊢ wpLoop cpu

theorem done (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) :
    path cpu c pc P [] pc P := by
  exact Binary.done (phys := phys) (T := T cpu) cpu c pc P

theorem step [BootWindow] {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Switch.Code} (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(T cpu ∗ P) iprop(T cpu ∗ P'))
    (htail : path cpu c pc' P' tail pf Q) (hfetch : fetchOK pc := by exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩) :
    path cpu c pc P ((pc, i) :: tail) pf Q := by
  obtain ⟨hr, ha, hal, hl, hu⟩ := hfetch
  have h1 := translate cpu hc pc (phys pc) (.InstructionFetch ()) (Or.inl rfl)
    ⟨hl, by omega, rfl⟩
  have h2 := translate cpu hc (pc + 2) (phys pc + 2) (.InstructionFetch ()) (Or.inl rfl)
    (by
      have he : phys (pc + 2) = phys pc + 2 := by
        simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [BitVec.add_comm (2 : Addr)]
      refine ⟨?_, ?_, he⟩ <;> simp <;> omega)
  exact Binary.step (phys := phys) (T := T cpu) (i := i)
    hc.hok.1 hc.hmie hc.he hr ha hal h1 h2 hexec htail

variable {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
  {xs ys : Switch.Code}

theorem path.append (hx : path cpu c pc P xs pc' P') (hy : path cpu c pc' P' ys pf Q) :
    path cpu c pc P (xs ++ ys) pf Q := by
  exact Binary.path.append (phys := phys) (T := T cpu) hx hy

theorem path.frame (hx : path cpu c pc P xs pf Q) (F : IProp GF) :
    path cpu c pc iprop(P ∗ F) xs pf iprop(Q ∗ F) := by
  exact Binary.path.frame (phys := phys) (T := T cpu) hx F

theorem path.consequence {A B : IProp GF} (hx : path cpu c pc P xs pf Q)
    (hin : A ⊢ P) (hout : Q ⊢ B) : path cpu c pc A xs pf B := by
  exact Binary.path.consequence (phys := phys) (T := T cpu) hx hin hout

end M0.Mapped
