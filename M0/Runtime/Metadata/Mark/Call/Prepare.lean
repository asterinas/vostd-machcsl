import M0.Runtime.Metadata.Mark.Call.Spec
import M0.Runtime.Metadata.Mark.Select.Proof

/-! Certify the conditional move, reusing the same argument layout
for all three different AUIPC/JALR target pairs. -/
namespace M0.Runtime.Metadata.Mark.Call
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)

set_option maxHeartbeats 1300000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n i : Nat}
    {r : FreeRAM} {s t : State} {j : Job} {x : Region}

def checked (b : BootConfig) (s : State) : State :=
  ⟨s.regs.set 10 (Track.region b).start,s.mem⟩

def args (b : BootConfig) (x : Region) (s : State) : State :=
  ⟨(checked b s).regs.set 11 (clip b x).lo,s.mem⟩

def called (j : Job) (b : BootConfig) (x : Region) (s : State) :=
  SegmentCall.invoked (metaSP+88) (ret j) (args b x s)

private def checkOps (p : PAddr) : List Instruction :=
  [⟨p,p+4,.load .ld 10 9 0xecc⟩,⟨p+4,p+8,.core (.simple (.branch .BLTU 10 11 6))⟩]

theorem compare (h : Ready b c done j i x s) :
    Early.run (pc j) s (check j) imageBank =
      some (if (Track.region b).start < x.start then pc j+10 else pc j+8,checked b s) := by
  have lower : PadIntegral.Read imageBank s.mem (Select.point-0x134) 8 (Track.region b).start :=
    ⟨by decide +kernel,h.stock.published.beginAt⟩
  have cond : bcond .BLTU ((checked b s).regs.get 10) ((checked b s).regs.get 11) =
      decide ((Track.region b).start < x.start) := by
    change bcond .BLTU (Track.region b).start (s.regs.get 11) = _
    rw [h.lo]; rfl
  apply Instruction.link (ops := checkOps (pc j)) (by cases j <;> kernel_rfl)
  unfold checkOps
  erw [PadIntegral.load (op := .ld) (x := (Track.region b).start) lower (by
      change s.regs.get 9 + (-0x134) = _; rw [h.info,BitVec.sub_eq_add_neg]),
    PadIntegral.branch (dest := pc j+10) _ (by cases j <;> decide +kernel) cond
      (by cases j <;> kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem bound (h : Ready b c done j i x s) :
    Route (check j ++ update j) (pc j) s (pc j+10) (args b x s) := by
  have route := compare h
  by_cases hit : (Track.region b).start < x.start
  · have same : args b x s = checked b s := by
      unfold args clip
      rw [BitVec.max_def,ite_eq_left (BitVec.le_of_lt hit)]
      exact congrArg (fun r => State.mk r s.mem) (set_known _ 11 _ h.lo)
    rw [same]
    rw [ite_eq_left hit] at route
    exact (Route.exactRun route).left _
  rw [ite_eq_right hit] at route
  apply (Route.exactRun route).append
  apply Route.exactRun
  apply Instruction.link (ops := [⟨pc j+8,pc j+10,.core (.simple (.add 11 0 10))⟩])
    (by cases j <;> kernel_rfl)
  erw [PadIntegral.move (Track.region b).start]
  unfold args clip
  rw [BitVec.max_def]
  split
  · next le =>
      unfold checked
      rw [BitVec.le_antisymm le (Nat.le_of_not_lt hit)]
      rfl
  rfl

private def upper : Job → BitVec 20
  | .kernel => 0xfffe9
  | _ => 0xfffea

private def lower : Job → BitVec 12
  | .unknown => 0x95a
  | .kernel => 0x4aa
  | .dtb => 0xb18

theorem prepare (h : Ready b c done j i x s) :
    Route (start j) (pc j) s j.kind.segment.base (called j b x s) :=
  (bound h).append (Route.exactRun (SegmentCall.run (pc j+10) (metaSP+88) (ret j)
    j.kind.segment 0x58 (upper j) (lower j) (s := args b x s) (sites := invoke j) h.sp
    (by cases j <;> kernel_rfl) (by kernel_rfl) (by cases j <;> kernel_rfl)
    (by cases j <;> kernel_rfl)))

end M0.Runtime.Metadata.Mark.Call
