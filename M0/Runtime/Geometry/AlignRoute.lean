import M0.Code.Advance
import M0.Runtime.Geometry.Align

/-! Match the alignment pass to the dispatcher and lift it to the
larger boot context with arbitrary disjoint words. -/

namespace M0.Runtime.Geometry.Alignment
open MachCSL M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Runtime.Geometry.Normalize M0.Runtime.View
open LeanRV64D hiding word
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def entries : List PAddr :=
  Align.indices.filterMap fun k => ((Align.all[k]?).bind List.head?).map Site.pc

theorem sites : program.flatten entries = some Align.program := by kernel_rfl
theorem blocks : entries.length = 32 := by decide +kernel

def footprint := (memory (fun _ => 0) (fun _ => 0) (fun _ => 0)).map area

def Stable (a : PAddr) (n : Nat) := ∀ p ∈ footprint, p.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Source (b : BootConfig) (s : Early.State) : Prop where
  sep : View.separated s.mem
  space : View.available s.mem ⟨(phys bound).toNat,0x60⟩
  gap : View.available s.mem ⟨Search.gapPA.toNat,0xf0⟩
  count : Report.Word s.mem Search.gapPA 8 3
  registers : Reserved.known s.regs initial = true
  gp : bootGP s.regs
  records : ∃ ds, hasSpan s.mem (input ds) ∧
    M0.Regions.Normalize.records ds kernelBytes b.blobBytes b

structure Result (b : BootConfig) (m : Memory) (t : Early.State) : Prop where
  ready : Reserved.known t.regs finished = true
  limit : t.regs.get 18 = b.limit
  gp : bootGP t.regs
  records : ∃ ds, hasSpan t.mem (input ds) ∧
    M0.Regions.Normalize.records ds (pageUp kernelBytes) (pageUp b.blobBytes) b
  ra : Report.Word t.mem (phys bound+0x40) 8 (rv_next% entry [370])
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem sameArea (ds f g : Bytes) : (memory ds f g).map area = footprint := by rfl

private theorem backing {b : BootConfig} (v : (layoutFor b).Valid) (ds f g : Bytes) :
    View.backed b.ram (memory ds f g) := by
  have h : footprint.all (fun p => decide
    (imageStart ≤ p.start ∧ p.start + p.len ≤ imageEnd)) = true := by decide +kernel
  intro p hp
  rw [sameArea] at hp
  obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact ⟨Nat.le_trans (Nat.le_of_lt v.before) lo, Nat.le_trans hi
    (Nat.le_of_lt (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)))⟩

theorem run {b : BootConfig} {s : Early.State} (v : (layoutFor b).Valid) (src : Source b s) :
    ∃ t, program.run b.ram base s 32 = some ((rv_next% base [114]),t) ∧ Result b s.mem t := by
  obtain ⟨f,hf⟩ := View.take (base := phys bound) src.space
  obtain ⟨g,hg⟩ := View.take (base := Search.gapPA) src.gap
  obtain ⟨ds,hd,records⟩ := src.records
  have sep : View.separated (memory ds f g) := by
    unfold View.separated
    rw [sameArea]
    decide +kernel
  have sub : Submem (memory ds f g) s.mem := by
    intro u hu
    simp only [memory,work,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact hd
    · exact hf
    exact hg
  have count : read g 0 8 = 3 := by
    have hit : (counter g).covers Search.gapPA 8 = true := by
      change (counter (fun _ => 0)).covers Search.gapPA 8 = true
      decide +kernel
    have h := (View.field src.sep hg hit).mp src.count
    simpa only [Span.read,Span.offset,Nat.sub_self] using h
  obtain ⟨x,exec,xs,save,ok,ra,out⟩ := execute v s.regs ds f g src.registers count records
  have gp : bootGP x.regs :=
    (Early.run_preserves (k := 3) (by decide +kernel) exec).trans src.gp
  have route := Replay.Program.of_sites sites (View.sites_bank (backing v ds f g) exec)
  rw [blocks] at route
  obtain ⟨t,ht,q,fr,_⟩ :=
    View.run (s := ⟨s.regs,memory ds f g⟩) (t := s) ⟨rfl,relate sep src.sep sub⟩ route
  unfold Scanned at ok
  split at ok
  case isFalse => contradiction
  rename_i regs
  have inc {a : Span} (ha : a ∈ [input xs,frame save]) : hasSpan t.mem a := by
    apply M0.Runtime.Geometry.Normalize.output q.2
    rw [← ok.2] at ha
    exact List.mem_of_mem_take ha
  refine ⟨t,ht,by rw [← q.1]; exact regs,by rw [← q.1]; exact ok.1,by rw [← q.1]; exact gp,
    ⟨xs,inc List.mem_cons_self,out⟩,?_,Allocation.runShape ht,?_⟩
  · have saved : hasSpan t.mem (frame save) := inc (by simp)
    have hit : (frame save).covers (phys bound+0x40) 8 = true := by
      change (frame (fun _ => 0)).covers (phys bound+0x40) 8 = true
      decide +kernel
    have off : (frame save).offset (phys bound+0x40) = 0x40 := by
      change (frame (fun _ => 0)).offset (phys bound+0x40) = 0x40
      decide +kernel
    rw [View.field q.2.2.1 saved hit,Span.read,off]
    exact ra
  intro a n val old free
  apply fr _ old
  change View.outside (memory ds f g) a n
  unfold View.outside
  rw [sameArea]
  exact free

end M0.Runtime.Geometry.Alignment
