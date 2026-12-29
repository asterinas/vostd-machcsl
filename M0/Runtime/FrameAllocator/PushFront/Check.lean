import M0.Code.Advance
import M0.Runtime.FrameAllocator.PushFront.Layout
import M0.Runtime.FrameAllocator.Enlist.Read
import M0.Runtime.Metadata.Steps

/-! Read the order from the new descriptor through the dynamic
translation, then index the list and choose the ID path. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read core branch load)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {assigned : Bool} {id total : PAddr}

def branchPC (assigned : Bool) := if assigned then tagPC true else ListId.entry .insert
def loaded (s : State) (k : Nat) := s.set 10 (BitVec.ofNat 64 k)
def checked (s : State) (k : Nat) (id : PAddr) (head : PAddr := 0) :=
  let u := (((loaded s k).set 11 32).set 10 (BitVec.ofNat 64 k <<< 5)).set 10 (Buddy.buddyVA k)
  (u.set 12 id).set 11 head

theorem checkRun {head : PAddr} (lim : k < 32) (set : s.regs.get 27 = Buddy.set)
    (identity : Report.Word s.mem (field k 24) 8 (if assigned then id else 0))
    (value : Report.Word s.mem (field k 0) 8 head) (nz : id ≠ 0) :
    Early.run testPC (loaded s k) test imageBank =
      some (branchPC assigned,checked s k (if assigned then id else 0) head) := by
  have small : bcond .BGEU (BitVec.ofNat 64 k) 32 = false := by
    simp [bcond,BitVec.ult_eq_decide]
    change k % 2^64 < 32
    omega
  have addr : (BitVec.ofNat 64 k <<< 5) + s.regs.get 27 = Buddy.buddyVA k := by
    rw [set,BitVec.add_comm]; rfl
  have useNew : bcond .BEQ (if assigned then id else 0) 0 = !assigned := by
    have ne : id ≠ 0#64 := nz
    cases assigned <;> simp [bcond,ne]
  have readId : Read imageBank s.mem (Buddy.buddyVA k+24) 8 (if assigned then id else 0) :=
    ⟨Buddy.legalVA lim 24,identity⟩
  have readHead : Read imageBank s.mem (Buddy.buddyVA k+0) 8 head :=
    ⟨Buddy.legalVA lim 0,value⟩
  apply Instruction.link (ops :=
    [⟨testPC,(rv_next% testPC [1]),.core (.simple (.addi 11 0 32))⟩,
     ⟨(rv_next% testPC [1]),(rv_next% testPC [2]),.core (.simple (.branch .BGEU 10 11 0x174))⟩,
     ⟨(rv_next% testPC [2]),(rv_next% testPC [3]),.core (.simple (.slli 10 10 5))⟩,
     ⟨(rv_next% testPC [3]),(rv_next% testPC [4]),.core (.simple (.add 10 10 27))⟩,
     ⟨(rv_next% testPC [4]),(rv_next% testPC [5]),.load .ld 12 10 24⟩,
     ⟨(rv_next% testPC [5]),(rv_next% testPC [6]),.load .ld 11 10 0⟩,
     ⟨(rv_next% testPC [6]),tagPC true,.core (.simple (.branch .BEQ 12 0 0x16))⟩]) (by kernel_rfl)
  erw [core 11 32,branch (dest := (rv_next% testPC [142])) false (by decide +kernel)
    (by exact small) (by kernel_rfl),Segment.shl (BitVec.ofNat 64 k <<< 5),
    Segment.add (Buddy.buddyVA k) (by exact addr),load (op := .ld) readId,
    load (op := .ld) readHead,branch (dest := ListId.entry .insert) (!assigned)
      (by decide +kernel) (by exact useNew) (by kernel_rfl)]
  cases assigned <;> rfl

theorem checkAt {head : PAddr} [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 2) (Slot.pa b lo 2))
    (lim : k < 32) (set : s.regs.get 27 = Buddy.set) (cursor : s.regs.get 9 = Unused.cursor lo)
    (order : Report.Word s.mem (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k))
    (identity : Report.Word s.mem (field k 24) 8 (if assigned then id else 0))
    (value : Report.Word s.mem (field k 0) 8 head) (nz : id ≠ 0) :
    Binary.path phys K cpu cfg entry (s.own cpu) headRows (branchPC assigned)
      ((checked s k (if assigned then id else 0) head).own cpu) := by
  have read := Enlist.load cpu hc access (s := s) dyn entry orderRow 9 10 16 (BitVec.ofNat 64 k)
    (by rw [cursor]; rfl) order
  exact read.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun (assigned := assigned) lim set identity value nz))

theorem checkPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 2) (Slot.pa b lo 2))
    (h : Ready b r s lo k assigned id total) (nz : id ≠ 0) :
    Binary.path phys K cpu cfg entry (s.own cpu) headRows (branchPC assigned)
      ((checked s k (if assigned then id else 0)).own cpu) :=
  checkAt (assigned := assigned) cpu hc bank access dyn h.small h.set h.cursor h.owned.order
    h.vacant.id h.vacant.head nz

end M0.Runtime.FrameAllocator.PushFront
