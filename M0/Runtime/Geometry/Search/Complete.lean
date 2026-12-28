import M0.Runtime.Geometry.Search.Correct
import M0.Runtime.Geometry.Search.Window
import M0.Runtime.Geometry.Compact.Link
import M0.Runtime.Geometry.Merge

/-! From the stack copy of an input table to the final return-value copy.
Source rows need not be sorted or disjoint. Capacity is measured before
compaction. The machine contract preserves the input array and gp.
Page alignment is required only for the partition interpretation. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def emitted (rs : List Region) (top : Nat) := (plan rs top).map Interval.row

def result (rs : List Region) (top : Nat) := Compact.compact (emitted rs top)

def sites (rs : List Region) (top : Nat) :=
  init ++ (program (plan rs top) ++ Compact.sites (emitted rs top))

def allSites := init ++ (window ++ Compact.window)

theorem sites_mem (rs : List Region) (top : Nat) : sites rs top ⊆ allSites := by
  intro i hi
  rw [allSites]
  rcases List.mem_append.mp hi with h | h
  · exact List.mem_append.mpr (.inl h)
  refine List.mem_append.mpr (.inr (List.mem_append.mpr ?_))
  rcases List.mem_append.mp h with h | h
  · exact .inl (trace_mem rs top h)
  · exact .inr (Compact.trace_mem _ h)

structure Correct (rs : List Region) (top : Nat) (output : List Region) : Prop where
  partition : Partition 0 top output
  separated : Compact.separated output
  length : output.length ≤ (emitted rs top).length
  lowest : ∀ a ∈ output, ∀ x, a.contains x → Lowest rs x a.tag

theorem result_correct {rs : List Region} {top : Nat}
    (fits : ∀ a ∈ rs, a.stop < 2^64) (positive : 0 < top)
    (endpt : top ∈ cuts rs) (aligned : ∀ y ∈ cuts rs, y % 4096 = 0) :
    Correct rs top (result rs top) := by
  obtain ⟨hp,tags⟩ := Compact.preserves (partition fits positive endpt aligned) (cut_fits fits endpt)
  obtain ⟨sep,len,_⟩ := Compact.shape (emitted rs top)
  refine ⟨hp,sep,len,?_⟩
  intro a ha x hx
  obtain ⟨b,hb,hy,h⟩ := (tags x a.tag).mp ⟨a,ha,hx,rfl⟩
  rw [← h]
  exact classified fits positive endpt b hb x hy

theorem run (r : RegMap) (xs : Bytes) {dst : Bytes} {rs : List Region} {top : Nat}
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (positive : 0 < top) (endpt : top ∈ cuts rs) (room : (pending rs 0 top).length ≤ 512) :
    ∃ t out, Early.run afterCopy ⟨liveRegs rs.length r (word top),work xs dst⟩
        (sites rs top) = some (Copy.entry,t) ∧ Merge.check t.regs = true ∧
      t.mem = work out dst ∧ t.regs.get 3 = r.get 3 ∧ encodes out (result rs top) := by
  obtain ⟨path,len⟩ := sweep rows cap fits positive endpt room
  have nonempty : 0 < rs.length := by
    cases rs with
    | nil => simp [cuts] at endpt
    | cons => simp
  obtain ⟨t,out,exec,ok,hm,enc⟩ := path.fromCopy r xs nonempty (cut_fits fits endpt) len
  have keeps : Early.keeps 3 allSites = true := by decide +kernel
  have gp := Early.run_preserves (k := 3) (List.all_eq_true.mpr fun i hi =>
    List.all_eq_true.mp keeps i (sites_mem rs top hi)) exec
  exact ⟨t,out,exec,ok,hm,gp,enc⟩

open Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (r : RegMap) (xs dst : Bytes) (rs : List Region) (top : Nat) :
    Binary.Contract GF where
  entry := afterCopy
  exitPC := Copy.entry
  code := Early.code allSites
  pre := (Early.State.mk (liveRegs rs.length r (word top)) (work xs dst)).own cpu
  post := iprop% ∃ (q : RegMap) (out : Bytes),
    ⌜Merge.check q = true ∧ q.get 3 = r.get 3 ∧ encodes out (result rs top)⌝ ∗
    (Early.State.mk q (work out dst)).own cpu

theorem valid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (r : RegMap) {xs dst : Bytes} {rs : List Region} {top : Nat}
    (mem : View.backed machine.ram (work xs dst))
    (rows : Rows dst 0 rs) (cap : rs.length ≤ 512) (fits : ∀ a ∈ rs, a.stop < 2^64)
    (positive : 0 < top) (endpt : top ∈ cuts rs) (room : (pending rs 0 top).length ≤ 512) :
    (contract (GF := GF) cpu r xs dst rs top).Valid phys (T cpu) cpu cfg := by
  obtain ⟨⟨q,m⟩,out,exec,check,hm,gp,enc⟩ := run r xs rows cap fits positive endpt room
  change m = _ at hm
  subst m
  have dy := Early.run_pathIn (bank := machine.ram) ⟨Nat.le_refl _,Nat.le_refl _⟩
    cpu cfg hc _ _ _ _ _ (View.sites_bank mem exec)
  have stat := Replay.Program.embed (ys := Early.code allSites) dy
    (fun _ h => List.map_subset (fun i : Site => (i.pc,i.row)) (sites_mem rs top) h)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists q, out
  iframe H
  ipureintro
  exact ⟨check,gp,enc⟩

end Search
end M0.Runtime.Geometry.Normalize
