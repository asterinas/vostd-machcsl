import M0.Runtime.Geometry.Compact.Proof
import M0.Runtime.Geometry.Compact.Partition
import M0.Runtime.Geometry.Emit.Link
import M0.Runtime.Program

/-! All compaction traces reuse the same ELF window, including the
singleton shortcut and the path that combines consecutive rows. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def window : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [260]), (rv_pc% KA.normalizeRegions [305])]

private theorem layout :
    window = normalizeRegions_at260 ++ normalizeRegions_at262 ++ normalizeRegions_at263 ++ one ++ normalizeRegions_at267 ++ equalSites ++ normalizeRegions_at278 ++ header ++
      compareSites ++ moveSites ++ normalizeRegions_at299 := by kernel_rfl

private theorem visit_mem (a b : BitVec 8) : visit a b ⊆ window := by
  intro i mem
  rw [layout]
  unfold visit at mem
  split at mem <;> simp only [List.mem_append] at mem ⊢ <;> grind only

private theorem tail_mem (a : BitVec 8) (rs : List Region) :
    tailSites a rs ⊆ window := by
  induction rs generalizing a with
  | nil =>
    rw [tailSites,layout]
    exact List.subset_append_right ..
  | cons y ys ih =>
    rw [tailSites,List.append_subset,List.append_subset]
    refine ⟨?_,visit_mem ..,ih _⟩
    intro i mem
    rw [layout]
    simp only [List.mem_append]
    grind only

theorem trace_mem (rs : List Region) : sites rs ⊆ window := by
  match rs with
  | [] =>
    intro i mem
    change i ∈ normalizeRegions_at260 ++ normalizeRegions_at262 ++ normalizeRegions_at299.drop 1 at mem
    rw [layout]
    simp only [List.mem_append] at mem ⊢
    rcases mem with h | h
    · grind only
    have := List.mem_of_mem_drop h
    grind only
  | [_] =>
    intro i mem
    change i ∈ normalizeRegions_at260 ++ normalizeRegions_at262 ++ (normalizeRegions_at263 ++ one ++ normalizeRegions_at299) at mem
    rw [layout]
    simp only [List.mem_append] at mem ⊢
    grind only
  | x :: y :: ys =>
    rw [sites,List.append_subset,List.append_subset]
    refine ⟨?_,visit_mem ..,tail_mem ..⟩
    intro i mem
    rw [layout]
    simp only [enter,List.mem_append] at mem ⊢
    grind only

open Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (r : RegMap) (xs dst : Bytes) (rs : List Region) :
    Binary.Contract GF where
  entry := exit
  exitPC := Copy.entry
  code := Early.code window
  pre := (Early.State.mk r (work xs dst)).own cpu
  post := iprop% ∃ (q : RegMap) (out : Bytes),
    ⌜Merge.check q = true ∧ q.get 3 = r.get 3 ∧ encodes out (compact rs)⌝ ∗
    (Early.State.mk q (work out dst)).own cpu

theorem valid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    {r : RegMap} {xs dst : Bytes} {rs : List Region}
    (mem : View.backed machine.ram (work xs dst))
    (start : Start r rs.length) (last : 2 ≤ rs.length → r.get 28 = word (rs.length-1))
    (enc : encodes xs rs) (hi : rs.length ≤ 512) :
    (contract (GF := GF) cpu r xs dst rs).Valid phys (T cpu) cpu cfg := by
  obtain ⟨⟨q,m⟩,out,run,check,hm,rows⟩ := finish (dst := dst) start last enc hi
  change m = _ at hm
  subst m
  have keeps : Early.keeps 3 window = true := by decide +kernel
  have gp := Early.run_preserves (k := 3) (List.all_eq_true.mpr fun i hi =>
    List.all_eq_true.mp keeps i (trace_mem rs hi)) run
  have dy := Early.run_pathIn (bank := machine.ram) ⟨Nat.le_refl _,Nat.le_refl _⟩
    cpu cfg hc _ _ _ _ _ (View.sites_bank mem run)
  have stat := Replay.Program.embed (ys := Early.code window) dy
    (fun _ h => List.map_subset (fun i : Site => (i.pc,i.row)) (trace_mem rs) h)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists q, out
  iframe H
  ipureintro
  exact ⟨check,gp,rows⟩

end M0.Runtime.Geometry.Normalize.Compact
