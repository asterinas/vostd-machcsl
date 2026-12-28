import M0.Runtime.Geometry.Publish
import M0.Runtime.Geometry.Selection.Safety

/-! Table-level MachCSL contract, including setup, publication, and return.
All data-dependent branches are covered by one static code footprint. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL M0.Bare M0.Mapped M0.Early M0.Regions.Normalize Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def tableSites := pre ++ loopBlocks.flatten ++ (finish true).flatten

private theorem included (rs : List Region) (high : Bool) :
    (pre ++ trace vacant rs) ++ (finish high).flatten ⊆ tableSites := by
  have fin : (finish high).flatten ⊆ (finish true).flatten := by
    cases high
    · intro x h
      obtain ⟨ys,mem,hit⟩ := List.mem_flatten.mp h
      refine List.mem_flatten.mpr ⟨ys,?_,hit⟩
      simp only [finish,Bool.false_eq_true,ite_false,ite_true,List.append_nil,
        List.mem_append] at mem ⊢
      exact mem.imp_left Or.inl
    exact List.Subset.refl _
  intro i hi
  simp only [tableSites,List.mem_append] at *
  exact hi.imp (fun m => m.imp_right fun h => trace_mem vacant rs h) fun h => fin h

theorem runTable {bank : RamBank} (image : Allocation.imageBank.Within bank)
    {rs : List Region} (ok : ∀ x ∈ rs, SoundRow x) (ne : rs ≠ []) (fits : rs.length ≤ 512)
    (r : RegMap) (xs d vs : Bytes) (enc : encodes (slice vs 0x38) rs) :
    let pools := vacant.select rs
    ∃ t, Early.run Allocator.checkPC (entryState r xs d vs)
      ((pre ++ trace vacant rs) ++ (finish pools.hasHigh).flatten) bank = some (Allocator.retPC,t) ∧
      inspectFor pools t = some (Allocator.tableMem vs) := by
  have h := selectTable ok ne fits r xs d vs
  dsimp only at h
  rw [Allocator.seedFor_eq _ _ enc,Early.observe] at h
  split at h
  case h_2 => contradiction
  rename_i pc t exec
  split at h
  case isFalse => contradiction
  rename_i good
  obtain rfl := (checkWord_eq _ _).mp good
  exact ⟨t,View.sites_bank (backing image rfl) exec,h⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def tableContract (cpu : CPU) (rs : List Region) (r : RegMap) (xs d vs : Bytes) :
    Binary.Contract GF where
  entry := Allocator.checkPC
  exitPC := Allocator.retPC
  code := Early.code tableSites
  pre := (entryState r xs d vs).own cpu
  post := iprop% ∃ t : Early.State,
    ⌜t.regs.get 3 = r.get 3 ∧ inspectFor (vacant.select rs) t = some (Allocator.tableMem vs) ∧
      (vacant.select rs).Inside rs⌝ ∗ t.own cpu

theorem tableValid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (within : Allocation.imageBank.Within machine.ram)
    {rs : List Region} (ok : ∀ x ∈ rs, SoundRow x) (ne : rs ≠ []) (fits : rs.length ≤ 512)
    (r : RegMap) (xs d vs : Bytes) (enc : encodes (slice vs 0x38) rs) :
    (tableContract (GF := GF) cpu rs r xs d vs).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,h⟩ := runTable within ok ne fits r xs d vs enc
  have sub := included rs (vacant.select rs).hasHigh
  have gp := Early.run_preserves (k := 3) (List.all_eq_true.mpr fun i hi =>
    List.all_eq_true.mp (show Early.keeps 3 tableSites = true by decide +kernel) i (sub hi)) exec
  have dy := Early.run_pathIn ⟨Nat.le_refl _,Nat.le_refl _⟩ cpu cfg hc _ _ _ _ _ exec
  have stat := Replay.Program.embed (ys := Early.code tableSites) dy
    (fun _ mem => List.map_subset (fun i : Site => (i.pc,i.row)) sub mem)
  unfold Binary.Contract.Valid
  dsimp only [tableContract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨gp,h,inside ok⟩

end M0.Runtime.Geometry.Selection
