import M0.Runtime.Geometry.Search.Complete

/-! A 513th distinct cut cannot be emitted. The machine computes that
interval first, then branches to the full-table handler before any of its
stores. The scratch array still encodes the first 512 intervals. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

private def fill (rs : List Region) : Nat → Nat → List Site
  | 0, x => (discover rs x).code ++ normalizeRegions_at246
  | n+1, x =>
    let a := discover rs x
    (a.code ++ push) ++ fill rs n a.hi

def overflowSites (rs : List Region) := init ++ fill rs 512 0

def overflowRows (rs : List Region) (top : Nat) :=
  (planFrom rs top 512 0).map Interval.row

private theorem fill_mem (rs : List Region) (n x : Nat) : fill rs n x ⊆ window := by
  induction n generalizing x with
  | zero =>
    intro i hi
    apply discover_mem rs x
    rw [fill,List.mem_append] at hi
    rcases hi with h | h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  | succ n ih =>
    rw [fill]
    dsimp only
    rw [List.append_subset]
    exact ⟨discover_mem ..,ih _⟩

theorem overflow_mem (rs : List Region) : overflowSites rs ⊆ allSites := by
  intro i hi
  rw [overflowSites,List.mem_append] at hi
  rw [allSites,List.mem_append,List.mem_append]
  rcases hi with h | h
  · exact .inl h
  · exact .inr (.inl (fill_mem rs 512 0 h))

private theorem below {rs : List Region} {x top : Nat} (h : 0 < (pending rs x top).length) :
    x < top := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos h
  obtain ⟨gt,le⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
  exact Nat.lt_of_lt_of_le gt le

private theorem full_run {rs : List Region} {dst : Bytes} {top : Nat}
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (endpt : top ∈ cuts rs) {x i n : Nat}
    (slots : i + n = 512) (many : n < (pending rs x top).length)
    {xs : Bytes} {s : Early.State}
    (hs : stageFor rs.length (work xs dst) (word i) (word x) (word top) s)
    (counted : read xs 0x3000 8 = word i) :
    ∃ t, Early.run cursor s (fill rs n x) = some (fullPC,t) ∧
      t.mem = work (emitAll i xs ((planFrom rs top n x).map Interval.row)) dst ∧
      t.regs.get 11 = 512 ∧ (planFrom rs top n x).length = n := by
  induction n generalizing x i xs s with
  | zero =>
    obtain rfl : i = 512 := by omega
    have step := discover_valid rows cap (future_exists fits endpt (below many))
    obtain ⟨t,run,pre⟩ := step xs hs
    have limit : t.regs.get 17 = 511 := pre.1.2.2.2.2.2.2.2.2.2.2.1
    have num : t.regs.get 11 = 512 := pre.2.1
    have stop := Normalize.full limit (by rw [num]; decide) bootMachine.ram
    have hm := pre.2.2.2.2.2.2
    exact ⟨t,run_chain run stop,hm,num,rfl⟩
  | succ n ih =>
    have positive := below (Nat.lt_trans (Nat.zero_lt_succ n) many)
    have cut := discover_next fits endpt positive
    have hi := cut.least top endpt positive
    have step := discover_valid rows cap (future_exists fits endpt positive)
    have dec := pending_step cut hi
    have more : n < (pending rs (discover rs x).hi top).length := by omega
    have nextLt := below (Nat.lt_of_le_of_lt (Nat.zero_le n) more)
    have slot : i < 512 := by omega
    obtain ⟨u,run,st,_⟩ := Interval.execute step cut.progress hi (cut_fits fits endpt) slot hs counted
    rw [ite_eq_left nextLt] at run
    obtain ⟨t,tail,hm,num,len⟩ := ih (by omega) more st (appendRow_count slot _ _)
    rw [fill,planFrom]
    dsimp only
    rw [ite_eq_left nextLt,List.map_cons,emitAll,List.length_cons,len]
    exact ⟨t,run_chain run tail,hm,num,rfl⟩

theorem overflow (r : RegMap) (xs : Bytes) {dst : Bytes} {rs : List Region} {top : Nat}
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (endpt : top ∈ cuts rs) (many : 512 < (pending rs 0 top).length) :
    ∃ t out, Early.run afterCopy ⟨liveRegs rs.length r (word top),work xs dst⟩
        (overflowSites rs) = some (fullPC,t) ∧ t.mem = work out dst ∧
      t.regs.get 3 = r.get 3 ∧ t.regs.get 11 = 512 ∧
      encodes out (overflowRows rs top) ∧ (overflowRows rs top).length = 512 := by
  have nonempty : 0 < rs.length := by
    cases rs with
    | nil => simp [cuts] at endpt
    | cons => simp
  have positive := below (Nat.lt_trans (by decide : 0 < 512) many)
  have test : bcond .BEQ (word top) 0 = false := by
    rw [bcond,Bool.eq_false_iff,ne_eq,beq_iff_eq]
    intro e
    have h := congrArg BitVec.toNat e
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cut_fits fits endpt)] at h
    exact (Nat.ne_of_gt positive) h
  obtain ⟨s,begin,st⟩ := beginScan r xs dst (word top) nonempty test
  have empty : encodes (count xs 0) [] := ⟨by kernel_rfl,by simp⟩
  obtain ⟨t,tail,hm,num,len⟩ := full_run rows cap fits endpt (i := 0) rfl many st empty.1
  have length : (overflowRows rs top).length = 512 := by rw [overflowRows,List.length_map,len]
  have enc := emitAll_encodes empty (overflowRows rs top) (by rw [length]; decide)
  have exec := run_chain begin tail
  have keeps : Early.keeps 3 allSites = true := by decide +kernel
  have gp := Early.run_preserves (k := 3) (List.all_eq_true.mpr fun i hi =>
    List.all_eq_true.mp keeps i (overflow_mem rs hi)) exec
  exact ⟨t,_,exec,hm,gp,num,enc,length⟩

open Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def overflowContract (cpu : CPU) (r : RegMap) (xs dst : Bytes) (rs : List Region) (top : Nat) :
    Binary.Contract GF where
  entry := afterCopy
  exitPC := fullPC
  code := Early.code allSites
  pre := (Early.State.mk (liveRegs rs.length r (word top)) (work xs dst)).own cpu
  post := iprop% ∃ (q : RegMap) (out : Bytes),
    ⌜q.get 3 = r.get 3 ∧ q.get 11 = 512 ∧ encodes out (overflowRows rs top) ∧
      (overflowRows rs top).length = 512⌝ ∗
    (Early.State.mk q (work out dst)).own cpu

theorem overflowValid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (r : RegMap) {xs dst : Bytes} {rs : List Region} {top : Nat}
    (mem : View.backed machine.ram (work xs dst))
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (endpt : top ∈ cuts rs) (many : 512 < (pending rs 0 top).length) :
    (overflowContract (GF := GF) cpu r xs dst rs top).Valid phys (T cpu) cpu cfg := by
  obtain ⟨⟨q,m⟩,out,exec,hm,gp,num,enc,len⟩ := overflow r xs rows cap fits endpt many
  change m = _ at hm
  subst m
  have dy := Early.run_pathIn (bank := machine.ram) ⟨Nat.le_refl _,Nat.le_refl _⟩
    cpu cfg hc _ _ _ _ _ (View.sites_bank mem exec)
  have stat := Replay.Program.embed (ys := Early.code allSites) dy
    (fun _ h => List.map_subset (fun i : Site => (i.pc,i.row)) (overflow_mem rs) h)
  unfold Binary.Contract.Valid
  dsimp only [overflowContract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists q, out
  iframe H
  ipureintro
  exact ⟨gp,num,enc,len⟩

end Search
end M0.Runtime.Geometry.Normalize
