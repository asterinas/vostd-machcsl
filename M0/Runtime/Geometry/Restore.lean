import M0.Code.Advance
import M0.Runtime.Geometry.Normalize
import M0.Memory.Regions.Normalize.Restore

/-! Lift both nested epilogues out of their local stack views.
The caller supplies the four live saved words of parse_memory_regions.
The normalization link was written by its own prologue. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Return
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation
open private M0.Runtime.Report.unchanged from M0.Runtime.TailResult

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def noStore (a : Act) := match a with | .store .. => false | _ => true

theorem readOnly {bank : RamBank} {pc pf : PAddr} {s t : State} {xs : List Site}
    (clean : xs.all (fun i => noStore i.act) = true)
    (exec : Early.run pc s xs bank = some (pf,t)) : t.mem = s.mem := by
  induction xs generalizing pc s with
  | nil => cases exec; rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at clean
    obtain ⟨hx,rest⟩ := clean
    rw [Early.run] at exec
    split at exec
    case isFalse => contradiction
    obtain ⟨⟨_,u⟩,act,tail⟩ := Option.bind_eq_some_iff.mp exec
    refine (ih rest tail).trans ?_
    cases he : x.act with
    | store => rw [he] at hx; contradiction
    | core =>
      rw [he,Act.run] at act
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp act
      cases eq; rfl
    | alu =>
      rw [he,Act.run] at act
      split at act <;> cases act
      rfl
    | jump =>
      simp only [he,Act.run] at act
      split at act
      · split at act <;> cases act <;> rfl
      contradiction
    | load =>
      rw [he,Act.run,Load.run,withWord_eq,applyWord_eq] at act
      split at act
      case isFalse => contradiction
      obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp act
      obtain ⟨⟨_,_⟩,rd,he'⟩ := Option.map_eq_some_iff.mp inner
      cases he'
      cases eq
      exact M0.Runtime.Report.unchanged rd

def top := Restore.top
def slot (a : PAddr) (j : Nat) := a + BitVec.ofNat 64 j
structure Links (m : Memory) : Prop where
  ra : Report.Word m (slot top 0x60) 8 Publish.start
  info : Report.Word m (slot top 0x58) 8 Copy.infoDst
  flag : Report.Word m (slot top 0x50) 8 Publish.flag
  tail : Report.Word m (slot top 0x48) 8 (KA.sp - 0x180)

def seed (up : Bytes) :=
  write (write (write (write up 0x48 8 (KA.sp - 0x180)) 0x50 8 Publish.flag)
    0x58 8 Copy.infoDst) 0x60 8 Publish.start

theorem field {m : Memory} {xs : Bytes} {a v : PAddr} {n j : Nat}
    (sep : View.separated m) (has : hasSpan m ⟨a,n,xs⟩) (h : Report.Word m (slot a j) 8 v)
    (top : a.toNat + n < 2^64 := by decide +kernel) (hj : j + 8 ≤ n := by decide +kernel) :
    read xs j 8 = v := by
  have off : (slot a j).toNat = a.toNat + j := by
    rw [slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have hit : (Span.mk a n xs).covers (slot a j) 8 = true := by
    apply inside_iff.mp
    simp only [area,Interval.inside]
    omega
  have r := (View.field sep has hit).mp h
  simpa only [Span.read,Span.offset,off,Nat.add_sub_cancel_left] using r

theorem Links.seed_eq {m : Memory} {up : Bytes} (h : Links m) (sep : View.separated m)
    (has : hasSpan m ⟨top,0x78,up⟩) : seed up = up := by
  rw [seed,Dram.unchanged _ (field sep has h.tail),Dram.unchanged _ (field sep has h.flag),
    Dram.unchanged _ (field sep has h.info),Dram.unchanged _ (field sep has h.ra)]

private theorem small (r : RegMap) (save up : Bytes)
    (hr : r.get 2 = sp) (ha : read save 0x40 8 = (rv_next% entry [370])) (hl : seed up = up) :
    ∃ q : RegMap, Early.run afterMerge ⟨r,Restore.mem save up⟩ Restore.sites =
      some (Publish.start,⟨q,Restore.mem save up⟩) ∧ Publish.ready q := by
  have test :
      let m := Restore.mem (write save 0x40 8 (rv_next% entry [370])) (seed up)
      observe afterMerge ⟨r.set 2 sp,m⟩ Restore.sites Publish.start Restore.check = some m := by
    dsimp only
    kernel_rfl
  dsimp only at test
  rw [set_known _ _ _ hr,Dram.unchanged _ ha,hl] at test
  exact ⟨_,Restore.checked _ test⟩

private theorem flat : program.flatten [afterMerge,(rv_next% entry [370])] = some Restore.sites := by
  kernel_rfl

theorem backing {m : Memory} {bank : RamBank} (inc : imageBank.Within bank)
    (sm : View.backed imageBank m) : View.backed bank m := by
  intro q h
  have inside := sm _ h
  exact ⟨Nat.le_trans inc.1 inside.1,Nat.le_trans inside.2 inc.2⟩

theorem run {m : Memory} {r : RegMap} {b : BootConfig} (plan : Plan b allowHigh)
    (sep : View.separated m) (lo : View.available m Buffers.deep) (hi : View.available m Geometry.Normalize.high)
    (hs : r.get 2 = sp) (ra : Report.Word m (phys bound+0x40) 8 (rv_next% entry [370]))
    (links : Links m) :
    ∃ q, program.run b.ram afterMerge ⟨r,m⟩ 2 = some (Publish.start,⟨q,m⟩) ∧
      Publish.ready q ∧ q.get 3 = r.get 3 := by
  obtain ⟨save,hf⟩ := View.take (base := phys bound) (n := 0x60)
    (Buffers.inside lo (by unfold Interval.inside; decide +kernel))
  obtain ⟨up,hu⟩ := View.take (base := top) (n := 0x78)
    (Buffers.inside hi (by unfold Interval.inside; decide +kernel))
  have head : Report.Word m (slot (phys bound) 0x40) 8 (rv_next% entry [370]) := ra
  obtain ⟨q,exec,ready⟩ := small r save up hs (field sep hf head) (links.seed_eq sep hu)
  have sub : Submem (Restore.mem save up) m := by
    intro u mem
    simp only [Restore.mem,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact hf
    exact hu
  have eq : (Restore.mem save up).map area =
      (Restore.mem (fun _ => 0) (fun _ => 0)).map area := rfl
  have ss : View.separated (Restore.mem save up) := by
    unfold View.separated
    rw [eq]
    decide +kernel
  have bk : View.backed imageBank (Restore.mem save up) := by
    unfold View.backed
    rw [eq]
    decide +kernel
  have gp := Early.run_preserves (k := 3) (by decide +kernel) exec
  have route := View.sites_bank (backing plan.image bk) exec
  obtain ⟨⟨a,t⟩,large,hr,_⟩ := simulation.block b.ram afterMerge Restore.sites
    (s := ⟨r,Restore.mem save up⟩) (t := ⟨r,m⟩) ⟨rfl,relate ss sep sub⟩ route
  have same : t = m := readOnly (by decide +kernel) large
  change q = a at hr
  subst t a
  exact ⟨q,Replay.Program.of_sites flat large,ready,gp⟩

end M0.Runtime.Geometry.Return
