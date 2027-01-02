import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Reserve

/-! Recover the remaining cache entries from the loop invariant.
An aligned run leaves the initial stock intact. A partial GiB
consumes one or two frames and unlocks only the installed tables. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {u : State} {x : BitVec 32}

abbrev Remaining (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) : Prop :=
  Stock img b m (reserve b r a).pending.reverse (reserve b r a).count word a

theorem Published.nested (h : Published img b s z r a word) (p : Plan b)
    (entry : Reached img b w u r a x word) (small : Cursor.wide b.limit = false)
    (more : residue b ≠ 0) : NestedInventory img b z.mem r a word := by
  obtain ⟨_,_,_,_,_,live,hit,_,packed,input,store,_,back⟩ := h.trace
  have med := medium more
  have prior := live.state.stock
  have debit := live.state.debit
  rw [tailPending,tailBalance,ite_eq_left med,ite_eq_left med] at prior
  rw [tailBalance,ite_eq_left med,ite_eq_left med] at debit
  exact hit.nested p entry small prior debit input.valid packed store back

theorem Exit.resources (h : Exit img b t r a word) (p : Plan b)
    (cov : Descriptor.covered b) (entry : Reached img b w u r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    Remaining img b t.mem r a word ∧ RootSlot t.mem a := by
  obtain ⟨_,before,out⟩ := h.trace
  split at out
  · rename_i done
    subst t
    refine ⟨?_,before.cursor.rootSlot⟩
    have stock := before.state.stock
    unfold Remaining
    unfold tailPending tailBalance at stock
    by_cases med : 2^21 ≤ b.limit.toNat % 2^30
    · rw [residue,ite_eq_left med] at done
      simp only [ite_eq_left med] at stock
      rw [oneReserve r a rest done]
      exact stock
    simp only [ite_eq_right med] at stock
    rw [twoReserve r a (by omega)]
    exact stock
  rename_i more
  have base : b.limit.toNat % 2^21 ≠ 0 := by
    rwa [residue,ite_eq_left (medium more)] at more
  obtain ⟨y,resume,ready⟩ := out.ready
  obtain ⟨_,_,_,pub,step,check,call⟩ := resume.trace
  obtain ⟨_,level,guard⟩ := step.writes
  have small := pub.cursor.small
  have slot : RootSlot y.mem a := by
    rw [call.mem.trans check.mem]
    exact (pub.cursor.rootSlot.after level).after guard
  have after : Remaining img b y.mem r a word := by
    have stock := (pub.nested p entry small more).stock
    rw [call.mem.trans check.mem,Remaining,twoReserve r a base]
    exact (stock.stack p level (by decide +kernel)).stack p guard (by decide +kernel)
  exact ⟨ready.keeps.stock p ready.descriptor.frame
    (reserveAway entry p cov small rest _ (.inr (.inr ⟨base,rfl⟩))) after,
    ready.keeps.cursor slot (by decide +kernel)⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
