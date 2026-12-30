import M0.Runtime.Kspace.Table.Claim.Code
import M0.Runtime.FrameAllocator.Resolve.Proof
import M0.Runtime.Metadata.Steps
import Batteries.Tactic.OpenPrivate

/-! Test alignment and read both published bounds before computing
the descriptor address. The frame comes from the successful request. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read core literal load branch)
open FrameMeta (trackedStart)
open private M0.Runtime.Metadata.Unused.shift from M0.Runtime.Metadata.Unused.Check

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

def checked (s : State) := s.set 14 0
def lower (b : BootConfig) (s : State) :=
  let u := (checked s).set 14 (PcRel.upper boundsPC KA.minPaddr)
  (u.set 15 (trackedStart b)).set 14 4
def upper (b : BootConfig) (s : State) :=
  ((lower b s).set 15 (PcRel.upper limitPC KA.maxPaddr)).set 15 b.limit

def located (b : BootConfig) (s : State) (a : PAddr) :=
  let u := ((upper b s).set 15 (-1)).set 11 (a >>> 6)
  ((u.set 14 Setup.metaBase).set 11 (Unused.cursor a)).set 16 (Slot.va a 5)

theorem aligned (arg : s.regs.get 11 = a) (ok : a.toNat % 4096 = 0) :
    Early.run entry s check imageBank = some (boundsPC,checked s) := by
  have low : s.regs.get 11 <<< 52 = 0 := by rw [arg]; exact M0.Runtime.Metadata.Unused.shift ok
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [Segment.shl 0 (by exact low),branch (dest := boundsPC) true
    (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem minRun (pub : Track.Published (Track.region b) s.mem)
    (arg : s.regs.get 11 = a) (ok : Slot.Frame b a) :
    Early.run boundsPC (checked s) bounds imageBank = some (limitPC,lower b s) := by
  have start : Read imageBank s.mem KA.minPaddr 8 (trackedStart b) :=
    ⟨by decide +kernel,pub.beginAt⟩
  have cmp : bcond .BLTU (s.regs.get 11) (trackedStart b) = false := by
    rw [arg]
    simp only [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (BitVec.le_def.mp ok.lower)
  apply Instruction.link (ops := rv_ops% bounds) (by kernel_rfl)
  erw [core 14 (PcRel.upper boundsPC KA.minPaddr),load (op := .ld) (x := trackedStart b) start,
    literal 4,branch (dest := rv_pc% KA.tableClaim [35]) false (by decide +kernel)
      (by exact cmp) (by kernel_rfl)]
  rfl

theorem maxRun (pub : Track.Published (Track.region b) s.mem)
    (arg : s.regs.get 11 = a) (ok : Slot.Frame b a) :
    Early.run limitPC (lower b s) limit imageBank = some (addressPC,upper b s) := by
  have stop : Read imageBank s.mem KA.maxPaddr 8 b.limit :=
    ⟨by decide +kernel,pub.endAt⟩
  have cmp : bcond .BGEU (s.regs.get 11) b.limit = false := by
    rw [arg]
    simp [bcond,BitVec.ult_eq_decide,BitVec.lt_def.mp ok.upper]
  apply Instruction.link (ops := rv_ops% limit) (by kernel_rfl)
  erw [core 15 (PcRel.upper limitPC KA.maxPaddr),load (op := .ld) (x := b.limit) stop,
    branch (dest := rv_pc% KA.tableClaim [35]) false (by decide +kernel)
      (by exact cmp) (by kernel_rfl)]
  rfl

theorem locate (b : BootConfig) (arg : s.regs.get 11 = a) :
    Early.run addressPC (upper b s) address imageBank = some (casPC,located b s a) := by
  have shift : s.regs.get 11 >>> 6 = a >>> 6 := by rw [arg]
  have base : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel
  apply Instruction.link (ops := rv_ops% address) (by kernel_rfl)
  unfold upper lower checked Early.State.set
  erw [literal (-1),Segment.shr (a >>> 6) (by exact shift),Segment.shl Setup.metaBase
    (by exact base),Segment.add (Unused.cursor a),Steps.addi (Unused.cursor a + 40)]
  rfl

theorem beforeRun (pub : Track.Published (Track.region b) s.mem)
    (arg : s.regs.get 11 = a) (ok : Slot.Frame b a) :
    Early.run entry s before imageBank = some (casPC,located b s a) :=
  Early.run_chain (Early.run_chain (Early.run_chain (aligned arg ok.aligned)
    (minRun pub arg ok)) (maxRun pub arg ok)) (locate b arg)

end M0.Runtime.Kspace.Table.Claim
