import M0.Runtime.Early.EarlyDecode

/-! Static basic blocks and repeated dynamic schedules. A path may visit
any checked instruction arbitrarily often. The persistent fetch windows
and physical ELF comparison are needed only once per static row. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 1200000

abbrev Blocks := List (List Site)

def replay (table : Blocks) (schedule : List Nat) : List Site :=
  schedule.flatMap fun n => (table[n]?).getD []

theorem replay_mem (table : Blocks) (schedule : List Nat) {x : Site}
    (h : x ∈ replay table schedule) : x ∈ table.flatten := by
  obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp h
  cases he : table[n]? with
  | none => simp [he] at hn
  | some ys =>
    refine List.mem_flatten.mpr ⟨ys, List.mem_of_getElem? he, ?_⟩
    simpa only [he, Option.getD_some] using hn

theorem codeOK_member (img : Image) {xs : Switch.Code}
    (h : codeOK img xs = true) {x : Addr × Row} (hx : x ∈ xs) :
    img.word (phys x.1).toNat = x.2.word := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨p, i⟩ := y
    rw [codeOK, MachCSL.Binary.codeOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact h.1
    exact ih h.2 hm

theorem codeOK_subset (img : Image) {xs ys : Switch.Code}
    (h : codeOK img ys = true) (hs : ∀ x ∈ xs, x ∈ ys) : codeOK img xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, i⟩ := x
    rw [codeOK, MachCSL.Binary.codeOK, Bool.and_eq_true, beq_iff_eq]
    exact ⟨codeOK_member (x := (p, i)) img h (hs _ (.head _)), ih fun y hy => hs _ (.tail _ hy)⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem windows_member (img : Image) {ys : Switch.Code} {x : Addr × Row} (hx : x ∈ ys) :
    windows (GF := GF) img ys ⊢ imgBytes (phys x.1) 4 (img.word (phys x.1).toNat) := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨p, i⟩ := y
    rw [windows, MachCSL.Binary.windows]
    rcases List.mem_cons.mp hx with rfl | hm
    · iintro ⟨H, _⟩
      iexact H
    iintro ⟨_, H⟩
    iapply ih hm $$ H

theorem windows_subset (img : Image) {xs ys : Switch.Code}
    (hs : ∀ x ∈ xs, x ∈ ys) :
    windows (GF := GF) img ys ⊢ windows img xs := by
  induction xs with
  | nil =>
    rw [windows, MachCSL.Binary.windows]
    iintro _
    iempintro
  | cons x xs ih =>
    obtain ⟨p, i⟩ := x
    rw [windows, MachCSL.Binary.windows]
    iintro #H
    isplit
    · iapply windows_member (x := (p, i)) img (hs _ (.head _)) $$ H
    iapply ih (fun y hy => hs _ (.tail _ hy)) $$ H

variable [CurCtx]

theorem path_subset {cpu : CPU} {c : MConf} {pc pf : Addr} {P Q : IProp GF}
    {xs ys : Switch.Code} (h : path cpu c pc P xs pf Q) (hs : ∀ x ∈ xs, x ∈ ys) :
    path cpu c pc P ys pf Q := by
  intro img hy
  specialize h img (codeOK_subset img hy hs)
  iintro ⟨Hw, H⟩
  iapply h
  iframe H
  iapply windows_subset img hs $$ Hw

theorem replay_path {cpu : CPU} {c : MConf} {pc pf : Addr} {P Q : IProp GF}
    (table : Blocks) (schedule : List Nat)
    (h : path cpu c pc P (code (replay table schedule)) pf Q) :
    path cpu c pc P (code table.flatten) pf Q := by
  refine path_subset h ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨i, replay_mem table schedule hi, rfl⟩

end M0.Early
