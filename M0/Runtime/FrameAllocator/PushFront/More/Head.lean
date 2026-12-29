import M0.Code.Advance
import M0.Runtime.FrameAllocator.PushFront.More.Spec
import M0.Runtime.FrameAllocator.PushFront.Links

/-! In a covered descriptor array, the old head's virtual address
cannot be null. Its backward link is null, so this branch replaces
the list's head instead of another descriptor's forward link. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {prev id len total tail : PAddr}

theorem cursor_ne (p : Plan b) (cov : Descriptor.covered b) (f : Slot.Frame b prev) :
    Unused.cursor prev ≠ 0 := by
  have hi : prev.toNat < b.limit.toNat := f.upper
  have top : b.limit.toNat = b.ram.limit := (FrameMeta.endpoints p.valid).2
  have lim := Buddy.limit p cov
  intro eq
  have low : (Unused.cursor prev).toNat = 0 := by rw [eq]; rfl
  rw [Unused.cursor,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show Setup.metaBase.toNat = 2^64-2^45 from by decide +kernel,
    Nat.mod_eq_of_lt (show prev.toNat / 2^6 + (2^64-2^45) < 2^64 by omega)] at low
  omega

def oldHead (b : BootConfig) (lo : PAddr) (k : Nat) (prev id : PAddr) (s : State) :=
  before b lo k id (checked s k id (Unused.cursor prev))

def newHead (b : BootConfig) (lo : PAddr) (k : Nat) (prev id : PAddr) (s : State) : State :=
  let t := oldHead b lo k prev id s
  ⟨(t.regs.set 12 0).set 13 (Buddy.buddyVA k),withHead b lo k id s.mem⟩

def update (b : BootConfig) (lo : PAddr) (k : Nat) (prev id : PAddr) (s : State) : State :=
  let t := newHead b lo k prev id s
  ⟨t.regs,put (Slot.pa b prev 1) 8 (Unused.cursor lo) t.mem⟩

def installed (b : BootConfig) (lo : PAddr) (k : Nat) (prev id : PAddr) (s : State) : State :=
  let t := update b lo k prev id s
  ⟨t.regs,links b lo t.mem (Unused.cursor prev)⟩

theorem headRun (h : Ready b r s lo k prev id len total tail)
    (nz : Unused.cursor prev ≠ 0) :
    Early.run (rv_next% priorPC [1]) ((oldHead b lo k prev id s).set 12 0) (move ++ replace) imageBank =
      some (editPC,newHead b lo k prev id s) := by
  have slot : Has (withTag b lo id s.mem) (field k 0) 8 :=
    (show Has s.mem (field k 0) 8 from ⟨_,h.list.head⟩).put _ _ _
  have branch : bcond .BEQ (Unused.cursor prev) 0 = false := by
    have ne : Unused.cursor prev ≠ 0#64 := nz
    simp [bcond,ne]
  apply Instruction.link (ops :=
    [⟨(rv_next% priorPC [1]),(rv_next% priorPC [2]),.core (.simple (.add 13 0 10))⟩,
     ⟨(rv_next% priorPC [2]),(rv_next% priorPC [3]),.core (.simple (.branch .BEQ 12 0 0x1fd6))⟩,
     ⟨headPC,(rv_next% headPC [1]),.store .sd 13 9 0⟩,
     ⟨(rv_next% headPC [1]),editPC,.core (.simple (.branch .BEQ 11 0 0x2e))⟩]) (by kernel_rfl)
  erw [PadIntegral.move (Buddy.buddyVA k),
    PadIntegral.branch (dest := headPC) true (by decide +kernel) (by rfl) (by kernel_rfl),
    Segment.store (op := .sd) (Buddy.legalVA h.small 0) slot (Unused.cursor lo)
      rfl (by exact h.cursor),
    PadIntegral.branch (dest := tailPC) false (by decide +kernel) (by exact branch) (by kernel_rfl)]
  rfl

theorem jumpRun (s : State) : Early.run (rv_next% editPC [1]) s joinRows imageBank = some (linksPC,s) := by
  apply Instruction.link (ops := [⟨(rv_next% editPC [1]),(rv_next% editPC [2]),.jump 0 44⟩]) (by kernel_rfl)
  erw [Steps.jump linksPC]
  rfl

theorem updated (b : BootConfig) (lo : PAddr) (k : Nat) (prev id : PAddr) (s : State) :
    Shape s.mem (update b lo k prev id s).mem :=
  (Shape.put _ _ _ _).trans ((Shape.put _ _ _ _).trans (Shape.put _ _ _ _))

end M0.Runtime.FrameAllocator.PushFront.More
