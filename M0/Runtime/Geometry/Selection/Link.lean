import M0.Runtime.Geometry.Selection.Proof

/-! Link every path of the selection loop to the instruction words from
the ELF and lift the register result to a framed MachCSL contract. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

open Iris Iris.BI Iris.ProofMode

private theorem visit_mem (k : Side) (lo hi : Bool) :
    (visit k lo hi).flatten ⊆ loopBlocks.flatten := by
  apply named_subset
  cases k <;> cases lo <;> cases hi <;> kernel_rfl

private theorem edges_mem : allocatorInit_at63 ++ allocatorInit_at61 ⊆ loopBlocks.flatten := by
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
    named_subset loopBlocks [allocatorInit_at63,allocatorInit_at61] (by kernel_rfl)

theorem trace_mem (s : Winners) (xs : List Region) :
    trace s xs ⊆ loopBlocks.flatten := by
  induction xs generalizing s with
  | nil => simp [trace]
  | cons x xs ih =>
    intro i mem
    simp only [trace,List.mem_append] at mem
    rcases mem with h | h | h | h
    · exact edges_mem (List.mem_append.mpr (.inl h))
    · unfold visitBody at h
      split at h
      · exact visit_mem _ _ _ h
      contradiction
    · exact edges_mem (List.mem_append.mpr (.inr h))
    · exact ih _ h

def Saved (r q : RegMap) : Prop :=
  q.get 2 = r.get 2 ∧ q.get 3 = r.get 3 ∧ q.get 8 = r.get 8

theorem saved {r q : RegMap} {m : Memory} {s : Winners} {xs : List Region} {bank : RamBank}
    (h : Early.run loopPC ⟨r,m⟩ (trace s xs) bank = some (splitPC,⟨q,m⟩)) : Saved r q := by
  have keep (k : Reg) (ok : Early.keeps k loopBlocks.flatten = true) : q.get k = r.get k :=
    Early.run_preserves (k := k) (List.all_eq_true.mpr fun i hi =>
      List.all_eq_true.mp ok i (trace_mem s xs hi)) h
  exact ⟨keep 2 (by decide +kernel),keep 3 (by decide +kernel),keep 8 (by decide +kernel)⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (p : Addr) (s : Winners) (xs : List Region)
    (r : RegMap) (m : Memory) : Binary.Contract GF where
  entry := loopPC
  exitPC := splitPC
  code := Early.code loopBlocks.flatten
  pre := (Early.State.mk r m).own cpu
  post := iprop% ∃ q, ⌜Saved r q ∧ Live q (limit p xs) (limit p xs) (s.select xs)⌝ ∗
    (Early.State.mk q m).own cpu

theorem valid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    {bank : RamBank} {m : Memory} {p : Addr} {r : RegMap} {s : Winners} {xs : List Region}
    (within : bank.Within machine.ram)
    (ok : ∀ y ∈ xs, SoundRow y) (ne : xs ≠ []) (room : p.toNat + 24*xs.length < 2^64)
    (rows : Rows bank m p xs) (live : Live r p (limit p xs) s) (v : s.Valid) :
    (contract (GF := GF) cpu p s xs r m).Valid phys (T cpu) cpu cfg := by
  obtain ⟨q,proof,final⟩ := execute ok ne room rows live v
  have dy := Early.run_pathIn within cpu cfg hc _ _ _ _ _ proof
  have stat := Replay.Program.embed (ys := Early.code loopBlocks.flatten) dy
    (fun _ mem => List.map_subset (fun i : Site => (i.pc,i.row)) (trace_mem s xs) mem)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists q
  iframe H
  ipureintro
  exact ⟨saved proof,final⟩

end M0.Runtime.Geometry.Selection
