import M0.Runtime.Kspace.Table.Cursor.Invoke
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! The wrapping test uses an unsigned comparison against the base.
It selects the physical limit unchanged, since the RAM range fits
the high canonical half of the address space. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (core move literal branch)
variable {s t u : State} {root limit : PAddr} {d : Nat} {x : BitVec 32}

def lo (d : Nat) := physical (Stack.addr d + 32)
def hi (d : Nat) := physical (Stack.addr d + 40)

private def comparePC := rv_pc% KA.initKernelTable [53]
private def savePC := rv_pc% KA.initKernelTable [57]
private def compute := rv_sites% KA.tableCursorSnapshot [resumePC,comparePC]
private def check := rv_sites% KA.tableCursorSnapshot [comparePC,savePC]
private def save := rv_sites% KA.tableCursorSnapshot [savePC,testPC]

def added (r : RegMap) (limit : PAddr) :=
  let r := ((r.set 10 (PcRel.upper resumePC KA.maxPaddr)).set 19 limit).set 10 (-1)
  (r.set 11 (direct 0)).set 21 (direct limit)

def loaded (r : RegMap) (limit : PAddr) :=
  let r := (added r limit).set 10 1
  ((r.set 10 (-1)).set 10 limit).set 12 (limit >>> 39)

def inspected (s : State) (limit : PAddr) (d : Nat) : State :=
  ⟨loaded s.regs limit,put (hi d) 8 (direct limit) (put (lo d) 8 (direct 0) s.mem)⟩

private theorem computeRun (h : Saved s t root limit x d) :
    Early.run resumePC t compute imageBank = some (comparePC,⟨added t.regs limit,t.mem⟩) := by
  have maxWord : PadIntegral.Read imageBank t.mem KA.maxPaddr 8 limit :=
    ⟨by decide +kernel,h.maximum⟩
  have add : limit + (direct 0) = direct limit := by
    rw [BitVec.add_comm]
    change ((0xffff800000000000 : PAddr) + 0) + limit = _
    exact congrArg (· + limit) (BitVec.add_zero _)
  have shift : (-1 : PAddr) <<< 47 = direct 0 := by decide +kernel
  apply Instruction.link (ops := rv_ops% compute) (by kernel_rfl)
  erw [core 10 (PcRel.upper resumePC KA.maxPaddr)]
  erw [PadIntegral.load (op := .ld) (x := limit) maxWord]
  erw [literal (-1),Segment.shl (direct 0) (by exact shift)]
  erw [Segment.add (direct limit) (by exact add)]
  rfl

private theorem checkRun (t : State) (range : Range limit) :
    Early.run comparePC ⟨added t.regs limit,t.mem⟩ check imageBank =
      some (savePC,⟨loaded t.regs limit,t.mem⟩) := by
  have mask : (-1 : PAddr) &&& limit = limit := by
    change BitVec.allOnes 64 &&& limit = _
    exact BitVec.allOnes_and
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [Steps.alu 1 (by
    change (if (direct 0).ult (direct limit) then (1 : PAddr) else 0) = 1
    rw [range.forward]; rfl)]
  erw [Steps.sub (-1),Segment.mask limit (by exact mask),Segment.shr (limit >>> 39)]
  rfl

private theorem saveRun (h : Saved s t root limit x d) (room : Room d) :
    Early.run savePC ⟨loaded t.regs limit,t.mem⟩ save imageBank =
      some (testPC,inspected t limit d) := by
  have first := room.slot 32
  have last := room.slot 40
  have write := Writes.store t.mem (lo d) 8 (direct 0)
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := Stack.addr d + 32) first.1.1
      (h.space first.1.2) (direct 0) (by exact congrArg (· + 32) h.stack),
    Segment.store (op := .sd) (va := Stack.addr d + 40) last.1.1
      (write.has (h.space last.1.2)) (direct limit) (by exact congrArg (· + 40) h.stack)]
  rfl

theorem inspectRun (h : Saved s t root limit x d) (range : Range limit) (room : Room d) :
    Early.run resumePC t inspect imageBank = some (testPC,inspected t limit d) := by
  rw [show inspect = compute ++ check ++ save by kernel_rfl]
  exact Early.run_chain (Early.run_chain (computeRun h) (checkRun t range)) (saveRun h room)

theorem Room.geometry (room : Room d) :
    (physical (Stack.addr d)).toNat + 8 ≤ (lo d).toNat ∧
    (lo d).toNat + 8 = (hi d).toNat ∧ (lo d).toNat + 16 ≤ initRoPA.toNat := by
  have start : (lo d).toNat = initStackPA.toNat + (d+32) := (room.slot 32).2
  have stop : (hi d).toNat = initStackPA.toNat + (d+40) := (room.slot 40).2
  have := room.base.2
  have := room.upper
  have : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  omega

theorem inspectedWords (room : Room d) (space : Walk.StackSpace t.mem) (limit : PAddr) :
    let m := (inspected t limit d).mem
    Word m (lo d) 8 (direct 0) ∧ Word m (hi d) 8 (direct limit) ∧ Writes t.mem m (lo d) 16 := by
  have write := Writes.store t.mem (lo d) 8 (direct 0)
  have done := Writes.store (put (lo d) 8 (direct 0) t.mem) (hi d) 8 (direct limit)
  have first : Has t.mem (lo d) 8 := space (room.slot 32).1.2
  have last : Has t.mem (hi d) 8 := space (room.slot 40).1.2
  have pos := room.geometry.2.1
  exact ⟨done.keep (same first _) (.inr (by omega)),same (write.has last) _,
    (write.widen (Nat.le_refl _) (by omega)).trans (done.widen (by omega) (by omega))⟩

end M0.Runtime.Kspace.Table.Cursor
