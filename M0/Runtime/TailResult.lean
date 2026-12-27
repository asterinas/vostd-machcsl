import M0.Runtime.Pools
import M0.Runtime.Budget
import M0.Runtime.Blocks.Bindings

/-! Contents of the machine state at the call to core::fmt::write.
Every observation uses a physical load in the owned spans. A word must
fit within one span. The checks do not rely on particular span indices.
All addresses saved as pointers retain the addressing mode used by OSTD. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Rust.PostFdt

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Report

/-- A little-endian word that can be borrowed and restored without
changing the enclosing span or the other resources. -/
def Word (m : Memory) (a : PAddr) (n : Nat) (x : BitVec (8*n)) : Prop :=
  Early.access a n none m = some (x,m)

private theorem unchanged {a : PAddr} {n : Nat} {m m' : Memory} {x : BitVec (8*n)}
    (h : Early.access a n none m = some (x,m')) : m' = m := by
  induction m generalizing m' x with
  | nil => contradiction
  | cons s rest ih =>
    rw [Early.access] at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    cases he : Early.access a n none rest with
    | none => rw [he] at h; contradiction
    | some p =>
      obtain ⟨w,tail⟩ := p
      rw [he] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact congrArg (s :: ·) (ih he)

/-- No comparison of the functions representing the span contents
is needed to check a word. -/
instance (m : Memory) (a : PAddr) (n : Nat) (x : BitVec (8*n)) :
    Decidable (Word m a n x) :=
  decidable_of_iff ((Early.access a n none m).map Prod.fst = some x) (by
    unfold Word
    constructor
    · intro h
      cases he : Early.access a n none m with
      | none => rw [he] at h; contradiction
      | some p =>
        obtain ⟨w,tail⟩ := p
        rw [he] at h
        exact congrArg some (Prod.ext (Option.some.inj h) (unchanged he))
    · intro h; rw [h]; rfl)

theorem Word.borrow [platform : Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {m : Memory} {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (h : Word m a n x) :
    owns (GF := GF) m ⊢ bytesPointsTo a n (DFrac.own 1) x ∗
      (bytesPointsTo a n (DFrac.own 1) x -∗ owns m) :=
  access_own (a:=a) (n:=n) (m:=m) (m':=m) (w:=x) (v:=none) h

def metaPA := KA.highPA FrameMeta.metaSP
def log := KA.highPA FrameMeta.logSP
def info := KA.highPA KA.earlyInfo
def alloc := KA.highPA KA.allocator
/-- CPU_LOCAL_STORAGES, a Once cell containing the AP pointer slice. -/
def storages := KA.highPA Blocks.cpuLocalStorages

/-- Saved callers, physical range and stack-backed formatting arguments.
The two endpoints describe the half-open physical range. -/
def Stack (b : BootConfig) (m : Memory) : Prop :=
  Word m metaPA 8 (FrameMeta.trackedStart b) ∧
  Word m (metaPA + 8) 8 b.limit ∧
  Word m (metaPA + 16) 8 (FrameMeta.trackedStart b) ∧
  Word m (metaPA - 8) 8 FrameMeta.resumePC ∧
  Word m (metaPA + 0x158) 8 (KA.ostdInit + 0xf6) ∧
  Word m (log + 0xf) 1 6 ∧
  Word m (log + 0x10) 8 1 ∧
  Word m (log + 0x18) 8 0 ∧
  Word m (log + 0x20) 8 (FrameMeta.metaSP + 0x68) ∧
  Word m (log + 0x28) 8 (FrameMeta.logSP + 0xf) ∧
  Word m (log + 0x30) 8 (KA.writeLog + 0x46 - 0x1000 - 0x338) ∧
  Word m (log + 0x38) 8 (FrameMeta.logSP + 0x10) ∧
  Word m (log + 0x40) 8 (KA.writeLog + 0x54 + 0x7000 + 0x226) ∧
  Word m (log + 0x48) 8 (FrameMeta.logSP + 0x20) ∧
  Word m (log + 0x50) 8 (KA.writeLog + 0x64 + 0x7000 + 0x20c) ∧
  Word m (metaPA + 0x38) 8 FrameMeta.metaSP ∧
  Word m (metaPA + 0x40) 8 (KA.frameMeta + 0xf4 - 0x5000 + 0x606)

def Published (b : BootConfig) (m : Memory) : Prop :=
  Word m (KA.highPA KA.currentCpu) 4 0 ∧
  Word m (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts) ∧
  Word m globalPA 8 (Rust.linearVA b.dtb) ∧
  Word m (globalPA + 8) 8 b.blobBytes ∧
  Word m oncePA 4 2 ∧ Word m earlyPA 4 2 ∧
  Word m (KA.highPA KA.isaExtensions + 16) 4 2 ∧
  Word m (KA.highPA KA.logState) 8 2 ∧
  Word m Rust.serialPA 4 0x102

/-- A normalized region occupies three doublewords. Only the first
byte of the final doubleword is part of the tag. -/
def Entry (m : Memory) (i : Nat) (r : Region) : Prop :=
  let a := info + 0x38 + BitVec.ofNat 64 (24 * i)
  Word m a 8 r.start ∧ Word m (a + 8) 8 r.size ∧ Word m (a + 16) 1 r.tag

def Regions (b : BootConfig) (m : Memory) : Prop :=
  let rs := (layoutFor b).regions
  Word m (info + 0x3038) 8 (BitVec.ofNat 64 rs.length) ∧
  ∀ i : Fin rs.length, Entry m i rs[i]

/-- The allocator lock has been released. Its cursor points past
the AP table and all copies in the low pool. The high cursor remains
at the start of the selected high pool. -/
def Allocator (b : BootConfig) (m : Memory) : Prop :=
  Word m alloc 4 0 ∧ Word m (alloc + 8) 8 1 ∧
  Word m (alloc + 0x10) 8 (layoutFor b).main.start ∧
  Word m (alloc + 0x18) 8 (Pools.lowEnd (layoutFor b)) ∧
  Word m (alloc + 0x20) 8 (Pools.highStart (layoutFor b)) ∧ Word m (alloc + 0x28) 8 (Pools.highEnd (layoutFor b)) ∧
  Word m (alloc + 0x30) 8 (BitVec.ofNat 64 (metaStart b)) ∧
  Word m (alloc + 0x38) 8 (Pools.highStart (layoutFor b))

/-- AP slots hold physical addresses. Their targets still have the
initial logical CPU ID. AP entry has not assigned individual IDs yet. -/
def Copy (b : BootConfig) (m : Memory) (i : Fin (b.harts - 1)) : Prop :=
  let dst := BitVec.ofNat 64 (copyStart b i)
  Word m ((layoutFor b).main.start + BitVec.ofNat 64 (8 * i.val)) 8 dst ∧
  Word m (dst + 0x418) 8 0xffffffff00000000 ∧
  Word m (dst + 0x430) 8 8 ∧
  Word m (dst + (KA.currentCpu - KA.cpuLocal)) 4 0

def Copies (b : BootConfig) (m : Memory) : Prop :=
  Word m storages 8 (if 1 < b.harts then Rust.linearVA (layoutFor b).main.start else 0) ∧
  Word m (storages + 8) 8 (BitVec.ofNat 64 (b.harts - 1)) ∧
  Word m (storages + 16) 4 (if 1 < b.harts then 2 else 0) ∧
  ∀ i : Fin (b.harts - 1), Copy b m i

variable (b : BootConfig) (m : Memory)
instance : Decidable (Stack b m) := by unfold Stack; infer_instance
instance : Decidable (Published b m) := by unfold Published; infer_instance
instance (i : Nat) (r : Region) : Decidable (Entry m i r) := by unfold Entry; infer_instance
instance : Decidable (Regions b m) := by unfold Regions; infer_instance
instance : Decidable (Allocator b m) := by unfold Allocator; infer_instance
instance (i : Fin (b.harts - 1)) : Decidable (Copy b m i) := by unfold Copy; infer_instance
instance : Decidable (Copies b m) := by unfold Copies; infer_instance

end Report

/-- Check the geometry as well as the stored table. This prevents
truncated endpoints from certifying an invalid physical partition. -/
private instance (l : RegionLayout) : Decidable l.Valid :=
  decidable_of_iff
    (0 < l.ram.base ∧ l.ram.base < l.kernelStart ∧ l.kernelStart < l.kernelEnd ∧
      l.kernelEnd < l.dtbStart ∧ l.dtbStart < l.dtbEnd ∧ l.dtbEnd < l.ram.limit ∧
      l.ram.limit < 2^64 ∧ l.ram.base % 4096 = 0 ∧ l.kernelStart % 4096 = 0 ∧
      l.kernelEnd % 4096 = 0 ∧ l.dtbStart % 4096 = 0 ∧ l.dtbEnd % 4096 = 0 ∧
      l.ram.limit % 4096 = 0) (by
        constructor <;> rintro ⟨a,b,c,d,e,f,t,p,q,r,s,u,v⟩ <;> exact ⟨a,b,c,d,e,f,t,p,q,r,s,u,v⟩)

structure Report (b : BootConfig) (s : Early.State) : Prop where
  count : 0 < b.harts ∧ b.harts < 2^32
  capacity : room b
  layout : (layoutFor b).Valid
  arguments : FrameMeta.arguments s.regs b
  stack : Report.Stack b s.mem
  published : Report.Published b s.mem
  regions : Report.Regions b s.mem
  allocator : Report.Allocator b s.mem
  copies : Report.Copies b s.mem

def report (b : BootConfig) (s : Early.State) : Bool :=
  let _ : Decidable (FrameMeta.arguments s.regs b) := by
    unfold FrameMeta.arguments bootGP
    infer_instance
  decide (0 < b.harts ∧ b.harts < 2^32) && decide (room b) && decide (layoutFor b).Valid &&
  decide (FrameMeta.arguments s.regs b) && decide (Report.Stack b s.mem) &&
  decide (Report.Published b s.mem) && decide (Report.Regions b s.mem) &&
  decide (Report.Allocator b s.mem) && decide (Report.Copies b s.mem)

theorem report_iff {b : BootConfig} {s : Early.State} : report b s = true ↔ Report b s := by
  simp only [report, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨lo,hi,hc,hv,ha,hs,hp,hr,hu,hk⟩
    exact ⟨⟨lo,hi⟩,hc,hv,ha,hs,hp,hr,hu,hk⟩
  · intro h
    exact ⟨h.count.1,h.count.2,h.capacity,h.layout,h.arguments,h.stack,h.published,
      h.regions,h.allocator,h.copies⟩

theorem report_sound {b : BootConfig} {s : Early.State} (h : report b s = true) : Report b s :=
  report_iff.mp h

/-- CURRENT_CPU is the logical bootstrap CPU (zero). The saved
hardware ID comes from the particular enabled hart selected by firmware. -/
def reportFor (b : BootConfig) (hid : Nat) (s : Early.State) : Bool :=
  report b s && decide (hid < 2^32) &&
    decide (Report.Word s.mem Rust.hartPA 4 (BitVec.ofNat 32 hid))

theorem reportFor_sound {b : BootConfig} {hid : Nat} {s : Early.State}
    (h : reportFor b hid s = true) :
    Report b s ∧ ∃ id : BitVec 32, Report.Word s.mem Rust.hartPA 4 id ∧ id.toNat = hid := by
  simp only [reportFor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨report_sound h.1.1,_,h.2,Nat.mod_eq_of_lt h.1.2⟩

namespace Report
variable {b : BootConfig} {s : Early.State}

/-- The count stored by the kernel is exact, including when the selected
firmware hart is not the first hart in the device tree. -/
theorem cpuCount (h : Report b s) :
    ∃ n : BitVec 32, Word s.mem (KA.highPA KA.numCpus) 4 n ∧ n.toNat = b.harts :=
  ⟨_,h.published.2.1,Nat.mod_eq_of_lt h.count.2⟩

/-- The actual entries in the published table cover the whole address
range through the end of RAM. Usable entries avoid the image and DTB. -/
theorem partition (h : Report b s) :
    ∃ rs : List Region,
      Word s.mem (info + 0x3038) 8 (BitVec.ofNat 64 rs.length) ∧
      (∀ i : Fin rs.length, Entry s.mem i rs[i]) ∧
      Partition 0 b.ram.limit rs ∧ rs.Pairwise (fun x y => x.stop ≤ y.start.toNat) ∧
      ∀ x ∈ rs, x.tag = 8 → b.ram.contains x.start x.size.toNat ∧
        (x.stop ≤ (layoutFor b).kernelStart ∨ (layoutFor b).kernelEnd ≤ x.start.toNat) ∧
        (x.stop ≤ b.dtbStart ∨ (layoutFor b).dtbEnd ≤ x.start.toNat) :=
  ⟨(layoutFor b).regions,h.regions.1,h.regions.2,h.layout.partition,h.layout.partition.separated,
    h.layout.usable⟩

/-- The published low cursor leaves space for the entire descriptor
request, or the high pool provides a single large enough interval. -/
theorem descriptorSpace (h : Report b s) :
    ∃ c : PAddr, Word s.mem (alloc + 0x30) 8 c ∧ Word s.mem (alloc + 0x18) 8 (Pools.lowEnd (layoutFor b)) ∧
      c.toNat = metaStart b ∧ c.toNat % 4096 = 0 ∧ b.ram.base ≤ c.toNat ∧
      c.toNat ≤ min b.dtbStart (2^32) ∧
      (c.toNat + FrameMeta.bytesFor b.ram ≤ min b.dtbStart (2^32) ∨ highRoom b) := by
  obtain ⟨_,_,_,lim,_,_,cursor,_⟩ := h.allocator
  have v := h.layout
  have bound : b.dtbStart < 2^64 := Nat.lt_trans v.blob (Nat.lt_trans v.after v.top)
  obtain ⟨aligned,lo,hi⟩ := h.capacity.descriptors v
  refine ⟨_,cursor,lim,?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show metaStart b < 2^64 by omega)]
  exact ⟨rfl,aligned,lo,hi,h.capacity.2⟩

/-- Each published AP pointer is read from a slot before the first
copy. Its full page fits before the next copy and the allocator cursor. -/
theorem apSlot (h : Report b s) (hb : b.Valid)
    (i : Fin (b.harts - 1)) :
    let slot := (layoutFor b).main.start + BitVec.ofNat 64 (8 * i.val)
    ∃ dst : PAddr, Word s.mem slot 8 dst ∧
      slot.toNat = (layoutFor b).kernelEnd + 8 * i.val ∧ slot.toNat + 8 ≤ copiesStart b ∧
      dst.toNat = copyStart b i ∧ copiesStart b ≤ dst.toNat ∧ dst.toNat % 4096 = 0 ∧
      dst.toNat + localBytes ≤ metaStart b ∧ metaStart b ≤ b.dtbStart ∧
      ∀ j : Fin (b.harts - 1), i < j → dst.toNat + localBytes ≤ copyStart b j := by
  have v := h.layout
  have bound : b.dtbStart < 2^64 := Nat.lt_trans v.blob (Nat.lt_trans v.after v.top)
  obtain ⟨lo,a,hi,e,sep⟩ := h.capacity.copies hb v i
  have slot : (layoutFor b).kernelEnd + 8 * i.val + 8 ≤ copiesStart b := by
    unfold copiesStart Processors.Request.bytesFor
    omega
  refine ⟨_,(h.copies.2.2.2 i).1,?_⟩
  rw [BitVec.toNat_add, v.mainSize.1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show (layoutFor b).kernelEnd + 8 * i.val < 2^64 by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show copyStart b i < 2^64 by omega)]
  exact ⟨rfl,slot,rfl,lo,a,hi,e,sep⟩

end Report
end M0.Runtime
