import MachCSL.WpMappedMem64
import MachCSL.WpAluFile

/-! Symbolic register and doubleword state for checked machine-code blocks.
Addresses in the slot list are physical. Every access below requires its
own translated address and the corresponding Iris ownership. -/

namespace MachCSL

variable [platform : Board] [LowRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Sail LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000 in
/-- Register-register XOR, including the compressed alias. -/
theorem execSpecF_xor (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (rd rs1 rs2 : BitVec 5)
    (hrd : rd ≠ 0#5) (R : RegMap) (p : Privilege := Privilege.Supervisor) :
    execSpecPP (GF := GF) cpu dq p c p c
      (instruction.RTYPE (regidx.Regidx rs2, regidx.Regidx rs1, regidx.Regidx rd, rop.XOR))
      pc npc₀ npc₀ (gprFile cpu R) (gprFile cpu (RegMap.set R rd (RegMap.get R rs1 ^^^ RegMap.get R rs2))) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  alu_file_r2 hrd

namespace Block

abbrev Slots := List (BitVec 64 × BitVec 64)

structure State where
  regs : RegMap
  slots : Slots

def lookup (a : BitVec 64) : Slots → Option (BitVec 64)
  | [] => none
  | (b, w) :: xs => if a = b then some w else lookup a xs

def replace (a v : BitVec 64) : Slots → Slots
  | [] => []
  | (b, w) :: xs => if a = b then (a, v) :: xs else (b, w) :: replace a v xs

theorem replace_same {a v : BitVec 64} {xs : Slots} (h : lookup a xs = some v) :
    replace a v xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, w⟩ := x
    by_cases e : a = b
    · subst b
      simp only [lookup, ↓reduceIte, Option.some.injEq] at h
      simp [replace, h]
    · simp only [lookup, e, ↓reduceIte] at h
      simp only [replace, e, ↓reduceIte, ih h]

variable [CurCtx]

def cells : Slots → IProp GF
  | [] => iprop(emp)
  | (a, w) :: xs => iprop(bytesPointsTo a 8 (DFrac.own 1) w ∗ cells xs)

def State.own (cpu : CPU) (s : State) : IProp GF := iprop(gprFile cpu s.regs ∗ cells s.slots)

theorem cells_append (xs ys : Slots) :
    cells (GF := GF) (xs ++ ys) ⊣⊢ cells xs ∗ cells ys := by
  induction xs with
  | nil => rw [List.nil_append, cells]; exact emp_sep.symm
  | cons x xs ih =>
    obtain ⟨a, w⟩ := x
    rw [List.cons_append, cells, cells]
    constructor
    · iintro ⟨Ha, Hxy⟩
      icases ih.1 $$ Hxy with ⟨Hx, Hy⟩
      iframe Ha Hx Hy
    · iintro ⟨⟨Ha, Hx⟩, Hy⟩
      iframe Ha
      iapply ih.2
      iframe Hx Hy

theorem access {a w : BitVec 64} {xs : Slots} (h : lookup a xs = some w) (v : BitVec 64) :
    cells (GF := GF) xs ⊢ bytesPointsTo a 8 (DFrac.own 1) w ∗
      (bytesPointsTo a 8 (DFrac.own 1) v -∗ cells (replace a v xs)) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b, u⟩ := x
    by_cases e : a = b
    · subst b
      simp only [lookup, ↓reduceIte, Option.some.injEq] at h
      subst u
      simp only [replace, ↓reduceIte, cells]
      iintro ⟨Hw, Hxs⟩
      iframe Hw
      iintro Hv
      iframe Hv Hxs
    · simp only [lookup, e, ↓reduceIte] at h
      simp only [replace, e, ↓reduceIte, cells]
      iintro ⟨Hu, Hxs⟩
      icases ih h $$ Hxs with ⟨Hw, Hclose⟩
      iframe Hw
      iintro Hv
      iframe Hu
      iapply Hclose
      iexact Hv

theorem keep {cpu : CPU} {c : MConf} {pc npc pf : BitVec 64} {i : instruction}
    {r r' : RegMap} (T : IProp GF) (xs : Slots)
    (h : execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      (gprFile cpu r) (gprFile cpu r')) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T ∗ State.own cpu ⟨r, xs⟩) iprop(T ∗ State.own cpu ⟨r', xs⟩) :=
  (h.frame (cells xs)).frameL T

theorem update {cpu : CPU} {c : MConf} {pc npc pf : BitVec 64} {i : instruction}
    {r r' : RegMap} {T : IProp GF} {a w v : BitVec 64} {xs : Slots}
    (hl : lookup a xs = some w)
    (h : execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T ∗ gprFile cpu r ∗ bytesPointsTo a 8 (DFrac.own 1) w)
      iprop(T ∗ gprFile cpu r' ∗ bytesPointsTo a 8 (DFrac.own 1) v)) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T ∗ State.own cpu ⟨r, xs⟩) iprop(T ∗ State.own cpu ⟨r', replace a v xs⟩) := by
  unfold State.own
  intro Φ
  iintro ⟨Hc, Hp, Hn, ⟨HT, Hr, Hxs⟩, HΦ⟩
  icases access hl v $$ Hxs with ⟨Hw, Hclose⟩
  iapply (h Φ)
  iframe Hc Hp Hn HT Hr Hw
  inext
  iintro Hc Hp Hn ⟨HT, Hr, Hv⟩
  iapply HΦ $$ Hc Hp Hn [HT Hr Hv Hclose]
  iframe HT Hr
  iapply Hclose
  iexact Hv

end Block
end MachCSL
