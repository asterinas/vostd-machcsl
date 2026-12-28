import M0.Runtime.Geometry.Bridge
import M0.Runtime.Geometry.Scope

/-! The reserved initrd query has returned None. The compiled parser
takes its no-initrd branch, checks table capacity, loads the DTB's
physical pointer and the 32-bit length from the saved FDT header,
and appends the third row. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.CollectEnd
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def pc := entry+0x3ec
def sites := Collect.Sites.b3 ++ Collect.Sites.b4 ++ Collect.Sites.b5
def initial : List (Reg × Addr) := [(2,frameSP),(8,2),(9,Collect.output),
  (20,destination+0x3000),(21,KA.deviceTree-0x20),(22,frameSP+0x3020)]

def saved := phys frameSP + 16
def header := globalPA + 20
def work (ds : Bytes) (a : Addr) (n : BitVec 32) : Memory :=
  [Geometry.Normalize.input ds,Metadata.slot Search.gapPA 8 2,Metadata.slot (phys Regions.source) 8 0,
    Metadata.slot saved 8 a,Metadata.slot header 4 n]
def footprint := (work (fun _ => 0) 0 0).map area
def table : Interval := ⟨(phys destination).toNat,0x3008⟩
def Stable (a : PAddr) (n : Nat) := table.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

private theorem flat : program.flatten [pc,entry+0x424,entry+0x42c] = some sites := by kernel_rfl

private theorem stores (r : RegMap) (ds : Bytes) (a : Addr) (n : BitVec 32) :
    Scope.checked table ⟨Reserved.update r initial,work ds a n⟩ sites = true := by kernel_rfl

def row (a len : Addr) : Region := ⟨a,len,5⟩
def complete (xs : Bytes) (s : State) : Prop :=
  if Reserved.known s.regs Alignment.initial then
    match s.mem with
    | d :: g :: _ =>
      if checkWord g.base Search.gapPA && g.len == 8 && checkWord (read g.bytes 0 8) 3 then
        d = Geometry.Normalize.input xs
      else False
    | _ => False
  else False

def size (x : BitVec 32) := BitVec.setWidth 64 (read (nthByte (n := 4) x) 0 4)
def withDtb (ds : Bytes) (a len : Addr) := (row a len).put ds 48

def fetch (a : Addr) := Load.extend .ld
  ((Metadata.slot saved 8 a).read (physical (frameSP+16)) 8)
def fetchSize (n : BitVec 32) := Load.extend .lwu
  ((Metadata.slot header 4 n).read (physical (KA.deviceTree-0x20+0x34)) 4)
def rawSet (ds : Bytes) (a len : Addr) :=
  let d := Geometry.Normalize.input ds
  let d := d.set (physical (destination+48)) 8 (some a)
  let d := d.set (physical (destination+56)) 8 (some len)
  d.set (physical (destination+64)) 1 (some 5)

private theorem computed (r : RegMap) (ds : Bytes) (a : Addr) (n : BitVec 32) (xs : Bytes) :
    obligations (fun _ => false) base (complete xs) pc ⟨Reserved.update r initial,work ds a n⟩ sites =
      (rawSet ds (fetch a) (fetchSize n) = Geometry.Normalize.input xs) := by
  kernel_rfl

private theorem size_eq {n : Nat} (top : n < 2^32) :
    size (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have readEq (x : BitVec 32) : read (nthByte (n := 4) x) 0 4 = x := by
    apply Allocation.read_word
    intro i _
    simp only [Nat.zero_add]
  rw [size,readEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

def Pair (b : BootConfig) (ds : Bytes) :=
  (ramFor b).atOffset ds 0 ∧ (kernel kernelBytes).atOffset ds 24

theorem records {b : BootConfig} {ds : Bytes} (pair : Pair b ds) :
    M0.Regions.Normalize.records (withDtb ds b.dtb b.blobBytes) kernelBytes b.blobBytes b := by
  have eq : Pair b (withDtb ds b.dtb b.blobBytes) = Pair b ds := by kernel_rfl
  have p := Eq.mpr eq pair
  refine ⟨p.1,p.2,?_,?_,?_⟩
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  kernel_rfl

private theorem fetch_eq (a : Addr) : fetch a = a := by
  have off : (Metadata.slot saved 8 a).offset (physical (frameSP+16)) = 0 := by
    change (Metadata.slot saved 8 0).offset (physical (frameSP+16)) = 0
    decide +kernel
  rw [fetch,Span.read,off]
  exact pack_eq a

private theorem fetchSize_eq {n : Nat} (top : n < 2^32) :
    fetchSize (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have off : (Metadata.slot header 4 (BitVec.ofNat 32 n)).offset
      (physical (KA.deviceTree-0x20+0x34)) = 0 := by
    change (Metadata.slot header 4 0).offset (physical (KA.deviceTree-0x20+0x34)) = 0
    decide +kernel
  rw [fetchSize,Span.read,off]
  exact size_eq top

private theorem rawSet_eq (ds : Bytes) (a len : Addr) :
    rawSet ds a len = Geometry.Normalize.input (withDtb ds a len) := by
  have off {i : Nat} (h : i ∈ [48,56,64]) (xs : Bytes) :
      (Geometry.Normalize.input xs).offset (physical (destination+BitVec.ofNat 64 i)) = i := by
    change (Geometry.Normalize.input (fun _ => 0)).offset (physical (destination+BitVec.ofNat 64 i)) = i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst i <;> decide +kernel
  have x := off (i := 48) (by decide)
  have y := off (i := 56) (by decide)
  have z := off (i := 64) (by decide)
  simp only [rawSet,Geometry.Normalize.input,Span.set,Span.offset] at x y z ⊢
  simp only [show (48 : Addr) = BitVec.ofNat 64 48 by rfl,
    show (56 : Addr) = BitVec.ofNat 64 56 by rfl,show (64 : Addr) = BitVec.ofNat 64 64 by rfl,
    x ds,y ds,z ds]
  rfl

structure Source (b : BootConfig) (s : State) : Prop where
  sep : View.separated s.mem
  regs : Reserved.known s.regs initial = true
  gp : bootGP s.regs
  rows : ∃ ds, hasSpan s.mem (Geometry.Normalize.input ds) ∧ Pair b ds
  count : Report.Word s.mem Search.gapPA 8 2
  initrd : Report.Word s.mem (phys Regions.source) 8 0
  addr : Report.Word s.mem saved 8 b.dtb
  len : Report.Word s.mem header 4 (BitVec.ofNat 32 b.dtbBytes)

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  regs : Reserved.known t.regs Alignment.initial = true
  gp : bootGP t.regs
  rows : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧
    M0.Regions.Normalize.records ds kernelBytes b.blobBytes b
  count : Report.Word t.mem Search.gapPA 8 3
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem inspect {s t : State} {xs : Bytes}
    (q : simulation.holds s t) (h : complete xs s) :
    Reserved.known t.regs Alignment.initial = true ∧ hasSpan t.mem (Geometry.Normalize.input xs) ∧
      Report.Word t.mem Search.gapPA 8 3 := by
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

theorem run {b : BootConfig} {s : State} (p : Plan b allowHigh) (sizeBound : b.dtbBytes < 2^32)
    (h : Source b s) :
    ∃ t, program.run b.ram pc s 3 = some (base,t) ∧ Done b s.mem t := by
  obtain ⟨ds,hd,pair⟩ := h.rows
  have test := computed s.regs ds b.dtb (BitVec.ofNat 32 b.dtbBytes) (withDtb ds b.dtb b.blobBytes)
  rw [Reserved.update_eq _ _ h.regs,fetch_eq,fetchSize_eq sizeBound,rawSet_eq] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test rfl)
  let localMem := work ds b.dtb (BitVec.ofNat 32 b.dtbBytes)
  have eq : localMem.map area = footprint := rfl
  have sub : Submem localMem s.mem := by
    intro v hv
    simp only [localMem,work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact hd
    · exact Metadata.extract h.count
    · exact Metadata.extract h.initrd
    · exact Metadata.extract h.addr
    exact Metadata.extract h.len
  have ss : View.separated localMem := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank localMem := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨s.regs,localMem⟩ s := ⟨rfl,relate ss h.sep sub⟩
  obtain ⟨t,large,q⟩ := simulation.block b.ram pc sites rel lifted
  have ht := Replay.Program.of_sites flat large
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  obtain ⟨regs,rows,count⟩ := inspect q complete
  refine ⟨t,ht,regs,by rw [← q.1]; exact gp,⟨_,rows,records pair⟩,count,runShape ht,?_⟩
  intro a n v old free
  have check := stores s.regs ds b.dtb (BitVec.ofNat 32 b.dtbBytes)
  rw [Reserved.update_eq _ _ h.regs] at check
  exact Scope.keep check rel exec large (Return.backing p.image bk) old free

end M0.Runtime.Geometry.CollectEnd
