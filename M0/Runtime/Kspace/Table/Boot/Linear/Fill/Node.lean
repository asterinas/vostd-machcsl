import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Index

/-! The descriptor cursor selects an installed sibling of the direct
map. Its data and unlocked flag survive every direct-map insertion
and the recursive release of the active branch. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {x : BitVec 32} {m : Memory} {c : PAddr}

theorem Complete.siblings (h : Complete img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Siblings b z.mem r a := by
  obtain ⟨_,out,finish⟩ := h.trace
  by_cases zero : b.limit.toNat % 2^30 = 0
  · rw [ite_eq_left zero] at finish
    subst z
    obtain ⟨_,_,reached,call⟩ := out.aligned zero
    obtain ⟨_,first⟩ := reached.first
    have init := (first.install small).1.siblings p cov small
    exact (init.after reached.live.siblings).after call.siblings
  rw [ite_eq_right zero] at finish
  obtain ⟨_,_,done⟩ := out.complete zero
  obtain ⟨_,prior,_⟩ := out.trace
  obtain ⟨_,_,entry,_⟩ := prior.partialPage zero
  exact (done.tables p cov entry).upper.siblings.after finish.siblings

theorem AtLookup.siblings (h : AtLookup img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Siblings b z.mem r a := by
  obtain ⟨_,done,out⟩ := h.trace
  exact (done.siblings p cov small).below p out.writes

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem idleNode (h : IdleChild b m c) (p : Plan b) :
    owns (GF := GF) m ⊢ ⌜Cursor.Node b m c 3 ∧ Report.Word m (Slot.pa b c 0) 2 0⌝ := by
  iintro Hm
  ihave %node := Cursor.nodeOfHeader p h.frame h.data h.space h.clear $$ Hm
  ihave %count := Table.Lock.half h.data $$ Hm
  ipureintro
  exact ⟨node,count⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
