import MachCSL.Power

/-! Separate groups of registers from the physical register ownership
that remains with a hart after the two interrupt pins have been sealed. -/

namespace MachCSL

variable [platform : Board]
open LeanRV64D Iris Iris.BI Iris.ProofMode Iris.Std

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def regPool (cpu : CPU) (f : RegFile) (free : Register → Prop) : IProp GF := iprop%
  ∃ m : RegMapF RegVal, ([∗map] k ↦ v ∈ m, (regName (GF := GF) cpu) ↪◯MAP[k] v) ∗
    ⌜∀ r : Register, free r → get? m (regIdx r) = some ⟨r, f r⟩⌝

def regGroup (cpu : CPU) (f : RegFile) (rs : List Register) : IProp GF := iprop%
  [∗list] r ∈ rs, r ↦ᵣ[cpu] (f r)

theorem regGroup_append (cpu : CPU) (f : RegFile) (xs ys : List Register) :
    regGroup cpu f (xs ++ ys) ⊢@{IProp GF} regGroup cpu f xs ∗ regGroup cpu f ys :=
  BigSepL.bigSepL_append.1

theorem regGroup_cons (cpu : CPU) (f : RegFile) (r : Register) (xs : List Register) :
    regGroup (GF := GF) cpu f (r :: xs) = iprop(r ↦ᵣ[cpu] (f r) ∗ regGroup cpu f xs) := rfl

theorem regGroup_nil (cpu : CPU) (f : RegFile) :
    regGroup (GF := GF) cpu f [] = iprop(emp) := rfl

def notPin (r : Register) : Prop := r ≠ .sig_seip ∧ r ≠ .sig_meip

theorem regPool_init (cpu : CPU) (f : RegFile) :
    regCellsNoPins (regName (GF := GF) cpu) f ⊢@{IProp GF} regPool cpu f notPin := by
  unfold regCellsNoPins regPool
  iintro H
  iexists delete (delete (regMapOf f) (regIdx Register.sig_seip)) (regIdx Register.sig_meip)
  iframe H
  ipureintro
  rintro r ⟨hs, hm⟩
  have h1 : regIdx .sig_seip ≠ regIdx r := fun h => hs (regIdx_injective h.symm)
  have h2 : regIdx .sig_meip ≠ regIdx r := fun h => hm (regIdx_injective h.symm)
  rw [LawfulPartialMap.get?_delete_ne h2, LawfulPartialMap.get?_delete_ne h1]
  exact regAgree_regMapOf f r

theorem regPool_restrict (cpu : CPU) (f : RegFile) {free keep : Register → Prop}
    (h : ∀ r, keep r → free r) :
    regPool cpu f free ⊢@{IProp GF} regPool cpu f keep := by
  unfold regPool
  iintro ⟨%m, H, %hm⟩
  iexists m
  iframe H
  ipureintro
  exact fun r hr => hm r (h r hr)

/-- Claim the registers in the given order and keep all other cells.
Duplicate requests are ruled out before touching ghost ownership. -/
theorem regPool_take (cpu : CPU) (f : RegFile) {free : Register → Prop}
    (rs : List Register) (hn : rs.Nodup) (hf : ∀ r ∈ rs, free r) :
    regPool cpu f free ⊢@{IProp GF}
      regGroup cpu f rs ∗ regPool cpu f (fun r => free r ∧ r ∉ rs) := by
  induction rs generalizing free with
  | nil =>
    rw [regGroup_nil]
    iintro H
    isplitr [H]
    · iempintro
    iapply regPool_restrict cpu f (fun _ hp => hp.1) $$ H
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.nodup_cons.mp hn
    let rest := fun s => free s ∧ s ≠ r
    have hf' : ∀ s ∈ rs, rest s := by
      intro s hs
      exact ⟨hf _ (List.mem_cons_of_mem _ hs), fun h => hr (h ▸ hs)⟩
    have hkeep : ∀ s, (free s ∧ s ∉ r :: rs) → rest s ∧ s ∉ rs := by
      simp only [rest, List.mem_cons]
      grind
    have htake : regPool cpu f free ⊢@{IProp GF} r ↦ᵣ[cpu] (f r) ∗ regPool cpu f rest := by
      unfold regPool regPointsTo regPointsToAt
      iintro ⟨%m, Hm, %hm⟩
      icases (BigSepM.bigSepM_delete (hm r (hf r List.mem_cons_self))).1 $$ Hm with ⟨Hr, Hm⟩
      iframe Hr
      iexists delete m (regIdx r)
      iframe Hm
      ipureintro
      rintro s ⟨hs, hne⟩
      have hidx : regIdx r ≠ regIdx s := fun h => hne (regIdx_injective h.symm)
      rw [LawfulPartialMap.get?_delete_ne hidx]
      exact hm s hs
    rw [regGroup_cons]
    iintro H
    icases htake $$ H with ⟨Hr, H⟩
    icases ih ht hf' $$ H with ⟨Hrs, H⟩
    iframe Hr Hrs
    iapply regPool_restrict cpu f hkeep $$ H

end MachCSL
