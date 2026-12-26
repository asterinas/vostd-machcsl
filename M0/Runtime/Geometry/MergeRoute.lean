import M0.Runtime.Geometry.Route
import M0.Runtime.Metadata.Table
import M0.Runtime.Allocation.ToMeta

/-! Lift the six-interval normalization to the full boot memory.
The output is a contiguous table suitable for the subsequent memcpy.
The caller can keep every owned word outside the two stack arrays. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions M0.Regions.Normalize
open M0.Runtime.View

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def scratch (xs : Bytes) : Span := ⟨phys tmp,0x3008,xs⟩
def input (ds : Bytes) : Span := ⟨phys destination,0x3000,ds⟩
def footprint := (Merge.work (fun _ => 0) (fun _ => 0)).map area

def Stable (a : PAddr) (n : Nat) := ∀ p ∈ footprint, p.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Source (b : BootConfig) (s : Early.State) : Prop where
  sep : View.separated s.mem
  space : View.available s.mem ⟨(phys tmp).toNat,0x3008⟩
  registers : Reserved.known s.regs (liveFor b) = true
  gp : bootGP s.regs
  records : ∃ ds, hasSpan s.mem (input ds) ∧
    M0.Regions.Normalize.records ds (pageUp kernelBytes) (pageUp b.blobBytes) b

structure Result (b : BootConfig) (m : Memory) (t : Early.State) : Prop where
  ready : Merge.ready t.regs
  gp : bootGP t.regs
  table : ∃ xs, hasSpan t.mem (scratch xs) ∧ encodes xs (layoutFor b).regions
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem sameArea (xs ds : Bytes) : (Merge.work xs ds).map area = footprint := by rfl

private theorem backing {b : BootConfig} (v : (layoutFor b).Valid) (xs ds : Bytes) :
    View.backed b.ram (Merge.work xs ds) := by
  have h : footprint.all (fun p => decide
    (imageStart ≤ p.start ∧ p.start + p.len ≤ imageEnd)) = true := by decide +kernel
  intro p hp
  rw [sameArea] at hp
  obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact ⟨Nat.le_trans (Nat.le_of_lt v.before) lo, Nat.le_trans hi
    (Nat.le_of_lt (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)))⟩

private theorem output {m t : Memory} {s : Span}
    (rel : simulation.rel m t) (mem : s ∈ m) : hasSpan t s := by
  obtain ⟨_,_,inc,f,fm,ft⟩ := rel
  obtain ⟨p,hp,sub⟩ := inc (area s) (List.mem_map_of_mem mem)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  refine ⟨d,hd,sub,?_⟩
  intro j hj
  simp only [Interval.inside, area] at sub
  rw [fm s mem _ hj,ft d hd _ (by omega)]
  exact congrArg f (by omega)

private theorem inspect {b : BootConfig} {x y : Early.State}
    (q : simulation.holds x y) (h : Merge.inspectFor b x = some ()) :
    Merge.ready y.regs ∧ ∃ xs, hasSpan y.mem (scratch xs) ∧ encodes xs (layoutFor b).regions := by
  unfold Merge.inspectFor at h
  split at h
  case h_2 => contradiction
  rename_i a d eq
  split at h
  case isFalse => contradiction
  rename_i ok
  have rel := q.2
  rw [eq] at rel
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq,Merge.contents_eq] at ok
  obtain ⟨⟨⟨⟨⟨ha,hn⟩,_⟩,_⟩,hr⟩,hc⟩ := ok
  have hs : scratch a.bytes = a := by
    cases a
    simp only at ha hn
    subst_vars
    rfl
  refine ⟨?_,a.bytes,output rel (by rw [hs]; exact List.mem_cons_self),hc⟩
  rw [← q.1]
  simp only [Merge.check,Merge.ready,Bool.and_eq_true,checkWord_eq,_root_.and_assoc] at hr ⊢
  exact hr

theorem merge {b : BootConfig} {s : Early.State} (v : (layoutFor b).Valid) (src : Source b s) :
    ∃ t, program.run b.ram afterCopy s 180 = some (Copy.entry,t) ∧ Result b s.mem t := by
  obtain ⟨xs,hx⟩ := View.take (base := phys tmp) src.space
  obtain ⟨ds,hd,records⟩ := src.records
  have sep : View.separated (Merge.work xs ds) := by
    unfold View.separated
    rw [sameArea]
    decide +kernel
  have sub : Submem (Merge.work xs ds) s.mem := by
    intro u hu
    simp only [Merge.work,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact hx
    exact hd
  have h := mergeOK v s.regs xs ds
  rw [Merge.startFor,Reserved.update_eq _ _ src.registers,seedFor_eq _ _ _ _ records,
    Early.observe] at h
  split at h
  case h_2 => contradiction
  rename_i pc u exec
  split at h
  case isFalse => contradiction
  rename_i he
  obtain rfl := (checkWord_eq _ _).mp he
  have gp : bootGP u.regs :=
    (Early.run_preserves (k := 3) (by decide +kernel) exec).trans src.gp
  have route := mergeRoute (backing v xs ds) exec
  obtain ⟨t,out,q,fr,_⟩ := View.run (s := ⟨s.regs,Merge.work xs ds⟩) (t := s) ⟨rfl,relate sep src.sep sub⟩ route
  obtain ⟨ready,table⟩ := inspect q h
  refine ⟨t,out,ready,?_,table,Allocation.runShape out,?_⟩
  · rw [← q.1]; exact gp
  intro a n v old free
  apply fr _ old
  change View.outside (Merge.work xs ds) a n
  unfold View.outside
  rw [sameArea]
  exact free

end M0.Runtime.Geometry.Normalize
