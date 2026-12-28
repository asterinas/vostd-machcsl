import M0.Runtime.Allocation.Spill.Failure
import M0.Runtime.Allocation.Spill.Selection

/-! Run the AP caller up to an out-of-memory error. The available number
of pages is computed from both ranges. Only that prefix needs backing.
The failed request leaves the Once cell empty and all earlier copies intact. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {b : BootConfig} {l : Layout b} {m u : Memory} {r : RegMap}

/-- The table already occupies the page-rounded prefix. -/
def Layout.availablePages (l : Layout b) :=
  l.cut + (l.arena.highLimit.toNat - l.upper.toNat) / 4096

theorem Layout.Valid.exhausted (v : l.Valid l.availablePages) :
    Exhausted l.arena (l.lo l.availablePages) (l.hi l.availablePages) 4096 := by
  obtain ⟨low,args⟩ := v.pageArgs l.availablePages
  refine ⟨low,args,v.high_aligned (Nat.le_refl _),?_,?_⟩
  · rw [v.low_eq,Nat.min_eq_right (show l.cut ≤ l.availablePages from Nat.le_add_right _ _)]
    change _ < copiesStart b + 4096 * l.cut + 4096
    unfold cut
    omega
  rw [v.high_eq (Nat.le_refl _),upperNat,availablePages,Nat.add_sub_cancel_left]
  change _ < l.upper.toNat + 4096 * ((l.arena.highLimit.toNat - l.upper.toNat) / 4096) + 4096
  omega

structure Stopped (l : Layout b) (m : Memory) (out : State) : Prop where
  link : out.regs.get 1 = Demand.page.failure + 16
  stack : out.regs.get 2 = callerSP
  gp : bootGP out.regs
  location : out.regs.get 10 = Demand.page.location
  empty : Empty out.mem
  fields : Fields l.arena out.mem (l.lo l.availablePages) 0 (l.hi l.availablePages)
  pages : ∃ start, Writes m start framePA 80 ∧ Changes start out.mem 16 ∧
    ∀ i < l.availablePages, Published l start out.mem i

private theorem failedChanges (m : Memory) :
    Changes m (Fallback.failedMem apFrame m pageLink) 16 := by
  have shape : Shape m (Fallback.failedMem apFrame m pageLink) :=
    ((Shape.put _ _ _ _).trans (.put _ _ _ _)).trans (.put _ _ _ _)
  refine ⟨shape,fun word _ st lk _ => other (other (other word st _) lk _) ?_ _⟩
  unfold apart at lk ⊢
  omega

private theorem failedAbove {a : PAddr} {n : Nat} {x : BitVec (8*n)} (p : Plan b true)
    (low : (table b).toNat ≤ a.toNat) (word : Word m a n x) :
    Word (Fallback.failedMem apFrame m pageLink) a n x := by
  rw [p.table_eq] at low
  refine other (other (other word ?_ _) ?_ _) ?_ _
  all_goals exact Or.inl (Nat.le_trans (by decide +kernel) low)

theorem outOfPages (v : l.Valid l.availablePages) (short : l.availablePages < b.harts-1)
    (args : Args b r) (h : Before l m l.availablePages) :
    ∃ (k : Nat) (t out : State), program.run b.ram KA.copyBsp ⟨r,m⟩ k =
        some (Demand.page.failure,t) ∧
      Early.run Demand.page.failure t Demand.page.sites b.ram = some (unwrapPC,out) ∧
      Stopped l m out := by
  obtain ⟨_,s,start,_,_,run,w,_,live,gp,inv⟩ := through v args h
  rw [show loopNext b l.availablePages = Demand.page.entry from ite_eq_left short] at run
  have ready : Demand.page.ready b s.regs := ⟨_,live⟩
  obtain ⟨_,t,out,fail,jump,post⟩ :=
    rejected (s := s) v.bank v.plan.image ready inv.fields v.exhausted
  refine ⟨_,t,out,transfer run fail,jump,post.handler,post.stack,post.gp.trans gp,post.location,
    ?_,post.fields,start,w,?_,?_⟩
  · rw [post.writes]
    exact ((h.empty.push w).keep inv.changes).keep (failedChanges s.mem)
  · rw [post.writes]
    exact inv.changes.trans (failedChanges s.mem)
  intro i hi
  rw [post.writes]
  have pub := inv.done i hi
  have q := v.page hi
  have low := v.plan.slotLow (Nat.le_of_lt (v.inLoop hi))
  exact pub.keep q (failedAbove v.plan low pub.cell)
    fun lo _ word => failedAbove v.plan (Nat.le_trans q.low lo) word

open Iris Iris.BI Iris.ProofMode M0.Mapped
variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def stoppedContract (cpu : CPU) (l : Layout b) (s : State) : Binary.Contract GF where
  entry := KA.copyBsp
  exitPC := unwrapPC
  code := program.rows ++ Early.code Demand.page.sites
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Stopped l s.mem t⌝ ∗ t.own cpu

theorem stoppedValid [BootWindow] {s : State} (cpu : CPU) {cfg : MConf}
    (hc : Config (GF := GF) cfg) (within : b.ram.Within machine.ram)
    (v : l.Valid l.availablePages) (short : l.availablePages < b.harts-1)
    (args : Args b s.regs) (h : Before l s.mem l.availablePages) :
    (stoppedContract (GF := GF) cpu l s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨_,_,out,run,jump,post⟩ := outOfPages v short args h
  have head := program.sound cpu hc within run
  have tail := Early.run_pathIn within cpu cfg hc _ _ _ _ _ jump
  unfold Binary.Contract.Valid
  dsimp only [stoppedContract]
  apply Binary.path.consequence (head.append tail)
  · iintro H; iexact H
  iintro H
  iexists out
  iframe H
  ipureintro
  exact post

end M0.Runtime.Allocation.Spill
