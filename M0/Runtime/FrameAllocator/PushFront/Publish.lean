import M0.Runtime.FrameAllocator.PushFront.Identity

/-! Publish the tag in the descriptor and write the first node as
both ends of the list. The old next and previous pointers are zero. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read branch load)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

def withTag (b : BootConfig) (lo id : PAddr) (m : Memory) := put (Slot.pa b lo 7) 8 id m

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
    Early.run (tagPC true+2) ⟨t.regs,withTag b lo id t.mem⟩ (go true) imageBank =
      some (if take then bodyPC+44 else bodyPC,before b lo k id t) := by
  apply Instruction.link (ops :=
    [⟨tagPC true+2,tagPC true+4,.core (.simple (.add 12 0 10))⟩,
     ⟨tagPC true+4,bodyPC,.core (.simple (.branch .BNE 11 0 0x2e))⟩]) (by kernel_rfl)
  erw [PadIntegral.move (Buddy.buddyVA k) (by exact ptr),
    branch (dest := bodyPC+44) take (by decide +kernel) (by exact cond)
      (by kernel_rfl)]
  cases take <;> rfl

private theorem goRun (q : Bool) (h : Tagged b r s t lo k id total) :
    Early.run (tagPC q+2) ⟨t.regs,withTag b lo id t.mem⟩ (go q) imageBank =
      some (bodyPC,before b lo k id t) := by
  cases q
  · apply Instruction.link (ops :=
      [⟨tagPC false+2,tagPC false+4,.core (.simple (.add 12 0 10))⟩,
       ⟨tagPC false+4,tagPC false+6,.core (.simple (.branch .BEQ 11 0 0x1fd6))⟩]) (by kernel_rfl)
    erw [PadIntegral.move (Buddy.buddyVA k) (by exact h.list),
      branch (dest := bodyPC) true (by decide +kernel) (by exact congrArg (fun x => bcond .BEQ x 0) h.nil)
        (by kernel_rfl)]
    rfl
  exact goAssigned (take := false) h.list (congrArg (fun x => bcond .BNE x 0) h.nil)

theorem publishRun (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Early.run bodyPC (before b lo k id t) (empty ++ tail) imageBank =
      some (linksPC,published b lo k id t) := by
  have readTail : Read imageBank (withTag b lo id t.mem) (Buddy.buddyVA k+8) 8 0 :=
    ⟨Buddy.legalVA h.ready.small 8,other h.ready.vacant.tail (.inr (l.before 8 7)) id⟩
  have headSlot : Has (withTag b lo id t.mem) (field k 0) 8 :=
    (show Has t.mem (field k 0) 8 from ⟨_,h.ready.vacant.head⟩).put _ _ _
  have tailSlot : Has (withHead b lo k id t.mem) (field k 8) 8 :=
    (show Has (withTag b lo id t.mem) (field k 8) 8 from ⟨_,readTail.2⟩).put _ _ _
  have address : t.regs.get 10 + 8 = Buddy.buddyVA k + 8 := by rw [h.list]
  apply Instruction.link (ops :=
    [⟨bodyPC,bodyPC+2,.load .ld 12 12 8⟩,
     ⟨bodyPC+2,bodyPC+4,.core (.simple (.add 13 0 10))⟩,
     ⟨bodyPC+4,bodyPC+6,.core (.simple (.branch .BNE 12 0 0x2e))⟩,
     ⟨bodyPC+6,bodyPC+8,.store .sd 13 9 0⟩,
     ⟨bodyPC+8,bodyPC+10,.core (.simple (.branch .BEQ 11 0 0x2e))⟩,
     ⟨tailPC,linksPC,.store .sd 10 9 8⟩]) (by kernel_rfl)
  erw [load (op := .ld) readTail,PadIntegral.move (Buddy.buddyVA k) (by exact h.list),
    branch (dest := tailPC-4) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.store (op := .sd) (Buddy.legalVA h.ready.small 0) headSlot (Unused.cursor lo)
      rfl (by exact h.ready.cursor),
    branch (dest := tailPC) true (by decide +kernel) (by exact congrArg (fun x => bcond .BEQ x 0) h.nil)
      (by kernel_rfl),
    Segment.store (op := .sd) (Buddy.legalVA h.ready.small 8) tailSlot (Unused.cursor lo)
      (by exact address) (by exact h.ready.cursor)]
  rfl

theorem publishPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 7) (Slot.pa b lo 7))
    (q : Bool) (h : Tagged b r s t lo k id total) :
    Binary.path phys K cpu cfg (tagPC q) (t.own cpu) (tagRows q) bodyPC
      ((before b lo k id t).own cpu) := by
  have tag := Fill.store cpu hc access (s := t) dyn (tagPC q) (tagRow q) 9 12 56 id
    (by rw [h.ready.cursor]; rfl) h.tag ⟨_,h.ready.owned.tag⟩
    (by cases q <;> rfl) (by cases q <;> decide +kernel)
  rw [show (tagRow q).npc (tagPC q) = tagPC q+2 by cases q <;> decide +kernel] at tag
  exact tag.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (goRun q h))

end M0.Runtime.FrameAllocator.PushFront
