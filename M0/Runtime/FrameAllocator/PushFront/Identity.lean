import M0.Runtime.FrameAllocator.PushFront.Check
import M0.Runtime.FrameAllocator.ListId.Link

/-! After either ID path the list and the descriptor writer agree
on the same nonzero ID and the counter contains its successor. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat}
    {assigned : Bool} {id total : PAddr}

structure Tagged (b : BootConfig) (r : RegMap) (s t : State) (lo : PAddr) (k : Nat)
    (id total : PAddr) : Prop where
  ready : Ready b r t lo k true id total
  list : t.regs.get 10 = Buddy.buddyVA k
  nil : t.regs.get 11 = 0
  tag : t.regs.get 12 = id
  trace : ∃ m, Writes s.mem m ListId.counter 8 ∧ Writes m t.mem (field k 24) 8

theorem reuse (h : Ready b r s lo k true id total) :
    Tagged b r s (checked s k id) lo k id total :=
  ⟨⟨h.sp,h.gp,h.cursor,h.size,h.set,h.saved,h.ret,h.stack,h.space,h.frame,h.small,h.owned,
    h.vacant,h.counter⟩,rfl,rfl,rfl,_,.refl _ _ _,.refl _ _ _⟩

def assignedState (t : State) (k : Nat) (id : PAddr) : State :=
  ⟨t.regs,put (field k 24) 8 id t.mem⟩

theorem assignRun (h : Ready b r s lo k false id total)
    (inc : ListId.Post (checked s k 0) t id) :
    Early.run (ListId.exitPC .insert) t install imageBank =
      some (tagPC false,assignedState t k id) := by
  have slot := inc.writes.has (show Has s.mem (field k 24) 8 from ⟨_,h.vacant.id⟩)
  have va : t.regs.get 10 = Buddy.buddyVA k := inc.keeps 10
  apply Instruction.link (ops :=
    [⟨ListId.exitPC .insert,tagPC false,.store .sd 10 12 24⟩]) (by kernel_rfl)
  erw [Segment.store (op := .sd) (Buddy.legalVA h.small 24) slot id
    (by exact congrArg (· + 24) va) (by exact inc.old)]
  rfl

theorem assignPost (l : Layout b lo k) (h : Ready b r s lo k false id total)
    (inc : ListId.Post (checked s k 0) t id) :
    Tagged b r s (assignedState t k id) lo k id total := by
  have incEdit : Writes s.mem t.mem ListId.counter 8 := inc.writes
  have setId : Writes t.mem (assignedState t k id).mem (field k 24) 8 := Writes.store _ _ _ _
  have before : ListId.counter.toNat+8 ≤ totalPA.toNat := by decide +kernel
  have saved := savedBelow (n := (assignedState t k id).mem) (fun old low =>
    setId.keep (incEdit.keep old (.inr low))
      (.inr (Nat.le_trans low (Nat.le_trans (by omega) (l.afterCounter 24))))) h.saved
  have frame {j : Nat} {x : PAddr} (hj : j < 8) (v : Word s.mem (Slot.pa b lo j) 8 x) :
      Word (assignedState t k id).mem (Slot.pa b lo j) 8 x :=
    setId.keep (incEdit.keep v (.inl (Nat.le_trans before
      (Nat.le_trans (by omega) (l.upperAt j hj))))) (.inl (l.before 24 j (by decide) hj))
  have list {j : PAddr} (ok : j ∈ [0,8,16,24]) (sep : apart 24 8 j 8)
      (v : Word s.mem (field k j) 8 0) : Word (assignedState t k id).mem (field k j) 8 0 :=
    setId.keep (incEdit.keep v (.inl (l.afterCounter j ok))) (l.pair 24 j (by decide) ok sep)
  refine ⟨⟨(inc.keeps 2).trans h.sp,(inc.keeps 3).trans h.gp,(inc.keeps 9).trans h.cursor,
    (inc.keeps 19).trans h.size,(inc.keeps 27).trans h.set,saved,h.ret,h.stack,
    fun hit => setId.has (incEdit.has (h.space hit)),h.frame,h.small,?_,?_,
    setId.keep inc.count (.inr (l.afterCounter 24))⟩,inc.keeps 10,inc.keeps 11,inc.old,
    t.mem,incEdit,setId⟩
  · exact ⟨frame (by decide) h.owned.first,frame (by decide) h.owned.second,
      frame (by decide) h.owned.order,frame (by decide) h.owned.tag,frame (by decide) h.owned.ref,
      frame (by decide) h.owned.vtable⟩
  exact ⟨list (by decide) (by decide) h.vacant.head,list (by decide) (by decide) h.vacant.tail,
    list (by decide) (by decide) h.vacant.length,same (incEdit.has ⟨_,h.vacant.id⟩) id,
    setId.keep (incEdit.keep h.vacant.total (.inl before)) (.inl (l.beforeTotal 24))⟩

def identityRows (assigned : Bool) : Switch.Code := if assigned then [] else newRows

theorem tagPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (l : Layout b lo k)
    (h : Ready b r s lo k assigned id total) (safe : id.toNat < 2^63-1) :
    ∃ t, Binary.path phys K cpu cfg (branchPC assigned)
      ((checked s k (if assigned then id else 0)).own cpu) (identityRows assigned)
      (tagPC assigned) (t.own cpu) ∧ Tagged b r s t lo k id total := by
  cases assigned
  · obtain ⟨t,run,inc⟩ := ListId.path cpu hc bank access .insert (s := checked s k 0) h.counter safe
    have assign := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (assignRun h inc)
    exact ⟨_,run.append assign,assignPost l h inc⟩
  exact ⟨_,Binary.done cpu _ _ _,reuse h⟩

end M0.Runtime.FrameAllocator.PushFront
