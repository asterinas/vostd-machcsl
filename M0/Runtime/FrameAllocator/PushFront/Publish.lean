import M0.Code.Advance
import M0.Code.Project
import M0.Runtime.FrameAllocator.PushFront.Identity
import M0.Runtime.FrameAllocator.Insertion.Links

/-! Publish the tag in the descriptor and write the first node as
both ends of the list. The old next and previous pointers are zero. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

def withTag := Insertion.withTag

def before (b : BootConfig) (lo : PAddr) (k : Nat) (id : PAddr) (t : State) : State :=
  ⟨t.regs.set 12 (Buddy.buddyVA k),withTag b lo id t.mem⟩

def withHead (b : BootConfig) (lo : PAddr) (k : Nat) (id : PAddr) (m : Memory) :=
  put (field k 0) 8 (Unused.cursor lo) (withTag b lo id m)

def withTail (b : BootConfig) (lo : PAddr) (k : Nat) (id : PAddr) (m : Memory) :=
  put (field k 8) 8 (Unused.cursor lo) (withHead b lo k id m)

def published (b : BootConfig) (lo : PAddr) (k : Nat) (id : PAddr) (t : State) : State :=
  ⟨(((before b lo k id t).regs).set 12 0).set 13 (Buddy.buddyVA k),withTail b lo k id t.mem⟩

theorem goAssigned {take : Bool} (ptr : t.regs.get 10 = Buddy.buddyVA k)
    (cond : bcond .BNE (t.regs.get 11) 0 = take) :
    Early.run (goPC true) ⟨t.regs,withTag b lo id t.mem⟩ (go true) imageBank =
      some (if take then (rv_next% bodyPC [18]) else bodyPC,before b lo k id t) := by
  exact Insertion.Publish.go (p := tagPC true) (reuse := true) (take := take) (xs := go true)
    (s := ⟨t.regs,withTag b lo id t.mem⟩) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) ptr cond

private theorem goRun (q : Bool) (h : Tagged b r s t lo k id total) :
    Early.run (goPC q) ⟨t.regs,withTag b lo id t.mem⟩ (go q) imageBank =
      some (bodyPC,before b lo k id t) := by
  cases q
  · exact Insertion.Publish.go (p := tagPC true) (reuse := false) (take := false) (xs := go false)
      (s := ⟨t.regs,withTag b lo id t.mem⟩) (by kernel_rfl) (by decide +kernel)
      (by decide +kernel) h.list (congrArg (fun x => bcond .BNE x 0) h.nil)
  exact goAssigned (take := false) h.list (congrArg (fun x => bcond .BNE x 0) h.nil)

theorem publishRun (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Early.run bodyPC (before b lo k id t) (empty ++ tail) imageBank =
      some (linksPC,published b lo k id t) := by
  have readTail : Read imageBank (withTag b lo id t.mem) (Buddy.buddyVA k+8) 8 0 :=
    ⟨Buddy.legalVA h.ready.small 8,other h.ready.vacant.tail (.inr (l.before 8 7)) id⟩
  have headSlot : Has (withTag b lo id t.mem) (field k 0) 8 :=
    (show Has t.mem (field k 0) 8 from ⟨_,h.ready.vacant.head⟩).put _ _ _
  exact Insertion.Publish.empty (s := before b lo k id t) (p := tagPC true) (base := Buddy.set)
    (k := k) (xs := empty ++ tail) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
    h.list h.ready.cursor h.nil rfl readTail (Buddy.legalVA h.ready.small 0) headSlot

theorem publishPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 7) (Slot.pa b lo 7))
    (q : Bool) (h : Tagged b r s t lo k id total) :
    Binary.path phys K cpu cfg (tagPC q) (t.own cpu) (tagRows q) bodyPC
      ((before b lo k id t).own cpu) := by
  have tag := Insertion.tagAt cpu hc access (u := t) (p := tagPC q) (tag := tagRow q)
    (tailPC := goPC q) dyn h.ready.cursor h.tag ⟨_,h.ready.owned.tag⟩
    (by cases q <;> rfl) (by cases q <;> decide +kernel) (by cases q <;> decide +kernel)
  exact tag.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (goRun q h))

end M0.Runtime.FrameAllocator.PushFront
