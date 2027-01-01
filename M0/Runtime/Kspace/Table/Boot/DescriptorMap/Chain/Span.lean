import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Guards

/-! A level-two guard can span several level-one tables. Model the
two independent intervals at a table boundary and select a fresh
run from the actual remaining byte count. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

structure Chunk where
  pa : PAddr
  va : PAddr
  bytes : PAddr

namespace Chunk

def first (b : BootConfig) : Chunk := ⟨base b,descriptorStart b,length b⟩
def start (c : Chunk) := slot .base c.va
def index (c : Chunk) := slot (.large .second) c.va
def count (c : Chunk) := Install.Series.length .base c.va c.bytes
def advance (c : Chunk) : Chunk :=
  ⟨Install.Series.pos .base c.pa c.count,Install.Series.pos .base c.va c.count,
    Install.Series.left .base c.bytes c.count⟩

def aim (c : Chunk) (k : Nat) : Descend.Aim :=
  ⟨c.pa,c.va,.base,BitVec.ofNat 16 k⟩

def request (c : Chunk) (child word : PAddr) : Install.Series.Request :=
  ⟨c.pa,c.va,c.bytes,.base,.large .second,child,word,false⟩

def table (c : Chunk) (word : PAddr) :=
  Install.pages (fun _ => 0) c.start (Install.Series.pos .base c.pa) word c.count

/-- The chosen page mode and total length of a single invocation.
The next iteration recomputes its own largest fitting page. -/
structure Valid (b : BootConfig) (c : Chunk) : Prop where
  span : Span .base c.pa c.va c.bytes
  top : c.pa.toNat + c.bytes.toNat ≤ 2^54
  low : 0xffffe00000000000 ≤ c.va.toNat
  limit : c.va + c.bytes = descriptorEnd b
  bound : (descriptorEnd b).toNat ≤ 0xffffe00040000000
  locked : livePage b = .large .second

variable {c : Chunk}

theorem Valid.request (h : Valid b c) :
    Install.Series.Valid (c.request child word) := by
  refine ⟨h.span,h.top,by change Page.base.tag ≤ (Page.large .second).tag; decide +kernel,?_⟩
  intro _ _ _
  exact ⟨Or.inl rfl,by intro bad; cases bad⟩

theorem Valid.addrs (h : Valid b c) :
    c.advance.pa.toNat = c.pa.toNat + c.count * 4096 ∧
    c.advance.va.toNat = c.va.toNat + c.count * 4096 ∧
    c.advance.bytes.toNat + c.count * 4096 = c.bytes.toNat :=
  h.span.addrs (Nat.le_refl _)

theorem Valid.progress (h : Valid b c) :
    0 < c.count ∧ c.advance.bytes.toNat < c.bytes.toNat := by
  have pos : 0 < c.count := h.span.nonempty
  have size := h.addrs.2.2
  exact ⟨pos,by omega⟩

theorem Valid.stop (h : Valid b c) : c.advance.va + c.advance.bytes = descriptorEnd b := by
  change c.va + Install.Series.offset .base c.count +
    (c.bytes - Install.Series.offset .base c.count) = _
  rw [BitVec.add_assoc,BitVec.add_comm (Install.Series.offset ..),BitVec.sub_add_cancel,h.limit]

theorem Valid.full (h : Valid b c) (more : c.advance.bytes ≠ 0) :
    c.start + c.count = 512 := by
  rcases h.span.last with lt|eq
  · have mult : c.advance.bytes.toNat % 4096 = 0 := (h.span.rangeAt (Nat.le_refl _)).multiple
    change c.advance.bytes.toNat < 4096 at lt
    have nz : 0 < c.advance.bytes.toNat := Nat.pos_of_ne_zero (fun eq => more (BitVec.eq_of_toNat_eq eq))
    omega
  exact eq

theorem Valid.limitNat (h : Valid b c) :
    (descriptorEnd b).toNat = c.va.toNat + c.bytes.toNat := by
  rw [← h.limit,BitVec.toNat_add,Nat.mod_eq_of_lt h.span.range.virtual]

theorem Valid.climb (h : Valid b c) (more : c.advance.bytes ≠ 0) :
    c.advance.index = c.index + 1 ∧ c.advance.start = 0 := by
  have aligned := h.span.range.target
  have endAt := h.limitNat
  have hi := h.bound
  have lo := h.low
  have addr := h.addrs.2.1
  have rest := h.addrs.2.2
  have nz : 0 < c.advance.bytes.toNat := Nat.pos_of_ne_zero (fun eq => more (BitVec.eq_of_toNat_eq eq))
  have full := h.full more
  change c.va.toNat / 4096 % 512 + c.count = 512 at full
  change c.advance.va.toNat / 2097152 % 512 = c.va.toNat / 2097152 % 512 + 1 ∧
    c.advance.va.toNat / 4096 % 512 = 0
  omega

theorem Valid.again (h : Valid b c) (more : c.advance.bytes ≠ 0)
    (page : largest c.advance.pa c.advance.va c.advance.bytes = .base) : Valid b c.advance := by
  have range : Loop.RangeAt c.advance.pa c.advance.va c.advance.bytes :=
    h.span.rangeAt (Nat.le_refl _)
  have fit := largest_fits (range.base more)
  rw [page] at fit
  obtain ⟨pa,va,left⟩ := h.addrs
  have top := h.top
  have low := h.low
  exact ⟨⟨range,fit,page⟩,by omega,by omega,h.stop,h.bound,h.locked⟩

end Chunk

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
