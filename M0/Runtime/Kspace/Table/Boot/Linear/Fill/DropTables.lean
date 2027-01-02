import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropHeaders

/-! Recover the active tables from the loop invariant. The level of
each descriptor is the stored byte, including the middle descriptor
on the path that immediately descended to 4 KiB leaves. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

structure Bottom (b : BootConfig) (m : Memory) (addr : PAddr) : Prop where
  frame : Slot.Frame b addr
  level : Word m (Slot.pa b addr 0 + 3) 1 1
  region : Memset.Region b.ram addr 4096
  flag : Has m (Unlock.flag b addr) 1

theorem Bottom.stack (h : Bottom b m child) (p : Plan b)
    (edit : Writes m n initStackPA initStackSize) : Bottom b n child := by
  have pos : (Slot.pa b child 0 + 3).toNat = (Slot.pa b child 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (h.frame.afterDataAt p 0 (by decide))
  exact ⟨h.frame,edit.keep h.level (.inl (by omega)),h.region,edit.has h.flag⟩

structure Tables (b : BootConfig) (s : State) (r : FreeRAM) (a word : PAddr) : Prop where
  upper : Ancestors b s.mem r a
  bottom : b.limit.toNat % 2^21 ≠ 0 → Bottom b s.mem (nestedPage b r a)
  gp : s.regs.get 3 = KA.cpuLocal
  isa : PTE.Encode.ISA s.mem word b.harts

theorem plainTables (h : Ready img b s r a word (slots b)) (done : residue b = 0) :
    Tables b s r a word := by
  have level := h.state.level
  have region := h.cursor.region
  have header := h.state.toTailHeader
  refine ⟨⟨h.state.parents,h.state.siblings,?_⟩,?_,h.gp,h.state.isa⟩
  · by_cases med : 2^21 ≤ b.limit.toNat % 2^30
    · rw [tailFrame,ite_eq_left med] at header region level
      rw [tailPage,ite_eq_left med] at level
      exact ⟨_,header,level,region⟩
    exact ⟨1,h.state.middle med⟩
  intro ne
  have small : ¬ 2^21 ≤ b.limit.toNat % 2^30 := by
    intro long
    rw [residue,ite_eq_left long] at done
    contradiction
  rw [tailFrame,ite_eq_right small] at header region level
  rw [tailPage,ite_eq_right small] at level
  obtain ⟨_,_,lock⟩ := header.locked
  exact ⟨header.frame,level,region,Segment.narrow ⟨_,lock⟩ (by decide)⟩

theorem mixedTables (h : ChildComplete img b s t r a word) (p : Plan b)
    (cov : Descriptor.covered b) (entry : Reached img b w u r a x word) (more : residue b ≠ 0) :
    Tables b t r a word := by
  obtain ⟨y,start,ready⟩ := h.ready
  obtain ⟨_,_,_,pub,step,check,call⟩ := start.trace
  obtain ⟨root,parent,diff⟩ := pub.away p cov entry
  have outer := pub.ancestors p more parent
  have desc := ready.descriptor
  obtain ⟨_,level,guard⟩ := step.writes
  have keep : Ancestors b y.mem r a := by
    rw [call.mem.trans check.mem]
    exact outer.stack p ((level.widen (by decide +kernel) (by decide +kernel)).trans
      (guard.widen (by decide +kernel) (by decide +kernel)))
  have fresh := (start.facts p).1
  have flag := Table.Claim.flagPos p desc.frame
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (desc.frame.afterDataAt p 0 (by decide))
  obtain ⟨_,_,old⟩ := fresh.locked
  have lock := ready.keeps.headers old (by omega) (.inl (by omega))
  exact ⟨keep.basePages p ready.keeps desc.frame (pendingPair b r a).2 root parent diff,
    fun _ => ⟨desc.frame,desc.level,desc.region,Segment.narrow ⟨_,lock⟩ (by decide)⟩,
    ready.gp,desc.isa⟩

theorem Exit.tables (h : Exit img b t r a word) (p : Plan b)
    (cov : Descriptor.covered b) (entry : Reached img b w u r a x word) :
    Tables b t r a word := by
  obtain ⟨_,before,out⟩ := h.trace
  split at out
  · subst t
    exact plainTables before (by assumption)
  exact mixedTables out p cov entry (by assumption)

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
