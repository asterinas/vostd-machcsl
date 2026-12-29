import M0.Code.Advance
import M0.Runtime.Geometry.CollectEnd

/-! A failed reserved-memory search falls through to the kernel-image
record. The address is derived from the actual loadedOffset word.
Both the length and physical start are checked against the linked ELF. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.CollectStart
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def pc := rv_next% entry [193]
def sites := Collect.Sites.parse_memory_regions_at193 ++ Collect.Sites.parse_memory_regions_at304 ++ Collect.Sites.parse_memory_regions_at306
def initial : List (Reg × Addr) := [(2,frameSP),(9,Collect.output),(20,destination+0x3000),
  (21,fdtAnchor),(22,frameSP+0x3020),(23,1)]
def final : List (Reg × Addr) := [(1,CollectEnd.pc),(10,Regions.source)] ++ CollectEnd.initial
def offsetPA := KA.highPA KA.loadedOffset
def empty := Search.gapPA+0x40

def work (ds : Bytes) : Memory :=
  [Geometry.Normalize.input ds,Metadata.slot Search.gapPA 8 1,Metadata.slot empty 8 0,
    Metadata.slot offsetPA 8 KA.linked.offset]
def footprint := (work (fun _ => 0)).map area

private theorem flat : program.flatten [pc,(rv_next% entry [304]),(rv_next% entry [306])] = some sites := by kernel_rfl

private theorem stores (r : RegMap) (ds : Bytes) :
    Scope.checked CollectEnd.table ⟨Reserved.update r initial,work ds⟩ sites = true := by kernel_rfl

def complete (xs : Bytes) (s : State) : Prop :=
  if Reserved.known s.regs final then
    match s.mem with
    | d :: g :: _ =>
      if checkWord g.base Search.gapPA && g.len == 8 && checkWord (read g.bytes 0 8) 2 then
        d = Geometry.Normalize.input xs
      else False
    | _ => False
  else False

def insert (ds : Bytes) := (kernel kernelBytes).put ds 24

def rawSet (ds : Bytes) :=
  let d := Geometry.Normalize.input ds
  let d := d.set (physical (destination+24)) 8 (some KA.linked.physBase)
  let d := d.set (physical (destination+32)) 8 (some kernelBytes)
  d.set (physical (destination+40)) 1 (some 4)


private theorem computed (r : RegMap) (ds : Bytes) :
    obligations (fun _ => false) KA.initramfs (complete (insert ds)) pc
      ⟨Reserved.update r initial,work ds⟩ sites =
      (rawSet ds = Geometry.Normalize.input (insert ds)) := by
  kernel_rfl

theorem rows {b : BootConfig} {ds : Bytes} (h : (ramFor b).atOffset ds 0) :
    CollectEnd.Pair b (insert ds) := by
  have eq : (ramFor b).atOffset (insert ds) 0 = (ramFor b).atOffset ds 0 := by kernel_rfl
  refine ⟨Eq.mpr eq h,?_,?_,?_⟩
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  kernel_rfl

structure Source (b : BootConfig) (s : State) : Prop where
  sep : View.separated s.mem
  regs : Reserved.known s.regs initial = true
  gp : bootGP s.regs
  row : ∃ ds, hasSpan s.mem (Geometry.Normalize.input ds) ∧ (ramFor b).atOffset ds 0
  count : Report.Word s.mem Search.gapPA 8 1
  reserved : Report.Word s.mem empty 8 0
  offset : Report.Word s.mem offsetPA 8 KA.linked.offset

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  regs : Reserved.known t.regs final = true
  gp : bootGP t.regs
  rows : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧ CollectEnd.Pair b ds
  count : Report.Word t.mem Search.gapPA 8 2
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → CollectEnd.Stable a n → Report.Word t.mem a n v

private theorem rawSet_eq (ds : Bytes) :
    rawSet ds = Geometry.Normalize.input (insert ds) := by
  have off {i : Nat} (h : i ∈ [24,32,40]) (xs : Bytes) :
      (Geometry.Normalize.input xs).offset (physical (destination+BitVec.ofNat 64 i)) = i := by
    change (Geometry.Normalize.input (fun _ => 0)).offset (physical (destination+BitVec.ofNat 64 i)) = i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst i <;> decide +kernel
  have x := off (i := 24) (by decide)
  have y := off (i := 32) (by decide)
  have z := off (i := 40) (by decide)
  simp only [rawSet,Geometry.Normalize.input,Span.set,Span.offset] at x y z ⊢
  simp only [show (24 : Addr) = BitVec.ofNat 64 24 by rfl,
    show (32 : Addr) = BitVec.ofNat 64 32 by rfl,show (40 : Addr) = BitVec.ofNat 64 40 by rfl,
    x ds,y ds,z ds]
  rfl

private theorem inspect {s t : State} {xs : Bytes}
    (q : simulation.holds s t) (h : complete xs s) :
    Reserved.known t.regs final = true ∧ hasSpan t.mem (Geometry.Normalize.input xs) ∧
      Report.Word t.mem Search.gapPA 8 2 := by
  unfold complete at h
  split at h
  case isFalse => contradiction
  rename_i hr
  split at h
  case h_2 => contradiction
  rename_i d g rest eq
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨base,len⟩,value⟩ := ok
  have hg : hasSpan t.mem g :=
    M0.Runtime.Geometry.Normalize.output q.2 (by rw [eq]; simp)
  refine ⟨by rw [← q.1]; exact hr,
    M0.Runtime.Geometry.Normalize.output q.2 (by rw [eq,h]; exact List.mem_cons_self),?_⟩
  have hit : g.covers Search.gapPA 8 = true := by
    simp only [Span.covers,base,len]
    decide +kernel
  rw [View.field q.2.2.1 hg hit]
  simpa only [Span.read,Span.offset,base,Nat.sub_self] using value

theorem run {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram pc s 3 = some (KA.initramfs,t) ∧ Done b s.mem t := by
  obtain ⟨ds,hd,row⟩ := h.row
  have test := computed s.regs ds
  rw [Reserved.update_eq _ _ h.regs,rawSet_eq] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test rfl)
  have eq : (work ds).map area = footprint := rfl
  have sub : Submem (work ds) s.mem := by
    intro v hv
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact hd
    · exact Metadata.extract h.count
    · exact Metadata.extract h.reserved
    exact Metadata.extract h.offset
  have ss : View.separated (work ds) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work ds) := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨s.regs,work ds⟩ s := ⟨rfl,relate ss h.sep sub⟩
  obtain ⟨t,large,q⟩ := simulation.block b.ram pc sites rel lifted
  have ht := Replay.Program.of_sites flat large
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  obtain ⟨regs,rowsOut,count⟩ := inspect q complete
  refine ⟨t,ht,regs,by rw [← q.1]; exact gp,⟨_,rowsOut,rows row⟩,count,runShape ht,?_⟩
  intro a n v old free
  have check := stores s.regs ds
  rw [Reserved.update_eq _ _ h.regs] at check
  exact Scope.keep check rel exec large (Return.backing p.image bk) old free

end M0.Runtime.Geometry.CollectStart
