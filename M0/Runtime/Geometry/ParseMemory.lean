import M0.Code.Advance
import M0.Runtime.Geometry.ParseCall

/-! Clear the record count, read the FDT Once after the acquire
fence and save the physical DTB address in the parser's frame. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.ParseMemory
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def sites : List Site := rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [41]),(rv_pc% KA.parse_memory_regions [57])]
def staticRegs : List (Reg × Addr) :=
  [(2,frameSP),(9,Collect.output),(20,0x3000),(22,frameSP+0x3020),(24,destination)]
def final : List (Reg × Addr) :=
  [(1,(rv_next% entry [57])),(2,frameSP),(9,Collect.output),(10,Regions.source),(11,KA.deviceTree),
   (18,KA.deviceTree),(20,destination+0x3000),(21,fdtAnchor),(22,frameSP+0x3020),
   (24,destination),(25,2)]
def work (x y : Bytes) : Memory :=
  [⟨Search.gapPA,8,x⟩,⟨CollectEnd.saved,8,y⟩,Metadata.slot oncePA 4 2]
def footprint := (work (fun _ => 0) (fun _ => 0)).map area
def written : Interval := ⟨CollectEnd.saved.toNat,0x3010⟩
def Stable (a : PAddr) (n : Nat) := written.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

private theorem flat : program.flatten [Regions.returnPC,(rv_next% entry [49])] = some sites := by kernel_rfl

def inspect (r : RegMap) (s : State) : Prop :=
  if Reserved.known s.regs final then
    match s.mem with
    | g :: f :: _ =>
      if checkWord g.base Search.gapPA && g.len == 8 && checkWord (read g.bytes 0 8) 0 &&
        checkWord f.base CollectEnd.saved && f.len == 8 then
        read f.bytes 0 8 = r.get 8 ∧ s.regs.get 8 = r.get 8 ∧ s.regs.get 19 = r.get 19
      else False
    | _ => False
  else False

private theorem stores (r : RegMap) (x y : Bytes) :
    Scope.checked written ⟨Reserved.update r staticRegs,work x y⟩ sites = true := by kernel_rfl

private theorem computed (r : RegMap) (x y : Bytes) :
    obligations (fun _ => false) KA.fdtMemory (inspect r) Regions.returnPC
      ⟨Reserved.update r staticRegs,work x y⟩ sites =
      (pack (r.get 8) = r.get 8 ∧ r.get 8 = r.get 8 ∧ r.get 19 = r.get 19) := by kernel_rfl

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  regs : Reserved.known t.regs final = true
  dtb : t.regs.get 8 = b.dtb
  addr : t.regs.get 19 = b.dtb
  gp : bootGP t.regs
  saved : Report.Word t.mem CollectEnd.saved 8 b.dtb
  count : Report.Word t.mem Search.gapPA 8 0
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem field {s : Span} {m : Memory} {v a : PAddr}
    (sep : View.separated m) (has : hasSpan m s) (base : s.base = a) (len : s.len = 8)
    (value : read s.bytes 0 8 = v) : Report.Word m a 8 v := by
  have hit : s.covers a 8 = true := by simp [Span.covers,base,len]
  rw [View.field sep has hit]
  simpa only [Span.read,Span.offset,base,Nat.sub_self] using value

theorem run {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Parse.Ready b s.regs)
    (lo : View.available s.mem Buffers.deep) (sep : View.separated s.mem)
    (flag : Report.Word s.mem oncePA 4 2) :
    ∃ t, program.run b.ram Regions.returnPC s 2 = some (KA.fdtMemory,t) ∧ Done b s.mem t := by
  obtain ⟨x,hx⟩ := View.take (base := Search.gapPA) (n := 8)
    (Buffers.inside lo (by unfold Interval.inside; decide +kernel))
  obtain ⟨y,hy⟩ := View.take (base := CollectEnd.saved) (n := 8)
    (Buffers.inside lo (by unfold Interval.inside; decide +kernel))
  have hr : Reserved.known s.regs staticRegs = true := by
    simp only [Reserved.known,staticRegs,List.all_cons,List.all_nil,Bool.and_eq_true,
      checkWord_eq,bne_iff_ne,h.stack,h.output,h.bytes,h.iter,h.dst,and_true]
    decide +kernel
  have test := computed s.regs x y
  rw [Reserved.update_eq _ _ hr,pack_eq] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test ⟨rfl,rfl,rfl⟩)
  have eq : (work x y).map area = footprint := rfl
  have sub : Submem (work x y) s.mem := by
    intro v hv
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact Metadata.extract flag
  have ss : View.separated (work x y) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work x y) := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨s.regs,work x y⟩ s := ⟨rfl,relate ss sep sub⟩
  obtain ⟨t,large,q⟩ := simulation.block b.ram Regions.returnPC sites rel lifted
  have ht := Replay.Program.of_sites flat large
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  unfold inspect at complete
  split at complete
  case isFalse => contradiction
  rename_i ready
  split at complete
  case h_2 => contradiction
  rename_i g d rest mem
  split at complete
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨ag,ng⟩,zero⟩,ad⟩,nd⟩ := ok
  have hg : hasSpan t.mem g := M0.Runtime.Geometry.Normalize.output q.2
    (by rw [mem]; exact List.mem_cons_self)
  have hd : hasSpan t.mem d := M0.Runtime.Geometry.Normalize.output q.2
    (by rw [mem]; simp)
  refine ⟨t,ht,by rw [← q.1]; exact ready,by rw [← q.1]; exact complete.2.1.trans h.addr,
    by rw [← q.1]; exact complete.2.2.trans h.dtb,by rw [← q.1]; exact gp,
    field q.2.2.1 hd ad nd (complete.1.trans h.addr),field q.2.2.1 hg ag ng zero,runShape ht,?_⟩
  intro a n v old free
  have check := stores s.regs x y
  rw [Reserved.update_eq _ _ hr] at check
  exact Scope.keep check rel exec large (Return.backing p.image bk) old free

end M0.Runtime.Geometry.ParseMemory
