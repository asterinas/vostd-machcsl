import M0.Runtime.Kspace.Table.Boot.Linear.Store
import M0.Runtime.Kspace.Table.Boot.Linear.Restore
import M0.Runtime.Kspace.Table.Boot.Linear.Inventory

/-! Return from the real allocation callback. The newly encoded
non-leaf is present in both the page and the stack copy. Both locks
are still owned by the mapper at this point. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open DirectMap

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

structure Attached (img : Image) (b : BootConfig) (s u z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ v, Stored img b s u v r a word ∧ Back v z (newPage b r a)

theorem Attached.inventory (h : Attached img b s u t r a word)
    (p : Plan b) (cov : Descriptor.covered b) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) :
    Inventory img b t.mem r a word (BitVec.ofNat 16 (count b + 1)) := by
  obtain ⟨_,⟨_,out,store⟩,back⟩ := h.trace
  have held := (out.inventory p cov small entry).1
  rw [back.mem,BitVec.ofNat_add]
  exact held.published p store.writes store.count

theorem Attached.fields (h : Attached img b s u t r a word) :
    t.regs.get 10 = 1 ∧ t.regs.get 11 = Slot.va (newPage b r a) 0 ∧
    t.regs.get 2 = entrySP ∧ t.regs.get 3 = KA.cpuLocal ∧
    ((Table.Enter.selected (extended b r a word) (count b) <<< 2) &&& Borrow.Setup.ppnMask) =
      newPage b r a ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b + 1)) ∧
    Report.Word t.mem (physical (entrySP+8)) 8 (pointer b r a) := by
  obtain ⟨_,out,back⟩ := h.trace
  rw [back.mem]
  exact ⟨back.tag,back.value,back.stack,back.gp,out.linked⟩

def attachRows := storeRows ++ AllocEntry.leaveRows

theorem attachSize : attachRows.length = 229 ∧ (attachRows.map Prod.fst).Nodup := by
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem attach (h : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (atCache : AtCache img b s u t a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.exitPC
      iprop(t.own cpu ∗ pages b real r a word) attachRows Vacancy.resumePC
      iprop(∃ z : State, ⌜Attached img b s u z r a word⌝ ∗ z.own cpu ∗ expandedPages b real r a word) := by
  have path := toStore (real := real) (rsw := rsw) cpu hc image p cov ram h small atCache
  refine Binary.path.bind (post := fun w => Stored img b s u w r a word)
    (own := fun w => iprop(w.own cpu ∗ expandedPages b real r a word))
    (xs := storeRows) (ys := AllocEntry.leaveRows) path ?_
  intro w stored
  obtain ⟨_,encoded,out⟩ := stored.trace
  obtain ⟨z,leave,back⟩ := encoded.back cpu hc image (Tree.access cpu hc b rsw) p h small out
  apply (leave.frame _).consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact ⟨w,stored,back⟩

end M0.Runtime.Kspace.Table.Boot.Linear
