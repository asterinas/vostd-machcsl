import M0.Code.Advance
import M0.Runtime.FrameAllocator.Insert.Spec
import M0.Runtime.Metadata.Borrow.Proof
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Steps
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.FrameAllocator.Insert
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Metadata Metadata.Borrow Allocation
open PadIntegral (Read core branch move load literal)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem layout : Callee.Frame.Layout 192 sp := by constructor <;> decide +kernel

/-- The SLL result is the chunk size. Subtracting one selects exactly
    its low 12+k address bits, independently of the allocator layout. -/
theorem alignedMask {lo : PAddr} {k : Nat} (small : k < 32)
    (aligned : lo.toNat % Buddy.chunkBytes k = 0) :
    (Buddy.size k - 1) &&& lo = 0 := by
  have power : Buddy.chunkBytes k = 2^(k+12) := by
    rw [Nat.pow_add]; rfl
  have pos : 1 ≤ Buddy.size k := by
    apply BitVec.le_def.mpr
    rw [Buddy.size_nat small,power]
    exact Nat.two_pow_pos _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_sub_of_le pos,Buddy.size_nat small,
    power,Nat.and_comm]
  rw [power] at aligned
  exact (Nat.and_two_pow_sub_one_eq_mod lo.toNat (k+12)).trans aligned

def initial (s : State) := ((Callee.Frame.pushed 192 sp s).set 27 Buddy.set).set 10 4096

def shifted (s : State) (k : Nat) := (initial s).set 19 (Buddy.size k)

def called (s : State) (k : Nat) : State :=
  let r := (shifted s k).regs
  let r := ((r.set 10 0).set 18 (BitVec.ofNat 64 k)).set 10 dst
  ⟨r.set 1 resumePC,put (physical dst) 8 0 (initial s).mem⟩

variable {s t : State} {lo : PAddr} {k : Nat}

private def initOps := rv_ops% setup
private def checkOps := rv_ops% check
private def resumeOps := rv_ops% resume

theorem start (h : Ready s lo k) :
    Early.run entry s (push ++ setup) imageBank = some (shiftPC,initial s) := by
  have save : Early.run entry s push imageBank =
      some (initPC,Callee.Frame.pushed 192 sp s) :=
    Callee.Frame.run (size := 192) (pc := entry) (by kernel_rfl)
      (by rw [h.spAt]; rfl) h.space layout
  refine Early.run_chain save ?_
  apply Instruction.link (ops := initOps) (by kernel_rfl)
  unfold initOps Callee.Frame.pushed
  erw [move Buddy.set (by exact h.set),core 10 4096]
  rfl

theorem pushWrites (s : State) : Writes s.mem (initial s).mem (physical (sp+88)) 104 :=
  Callee.Frame.footprint s layout

theorem maskWrites (s : State) (k : Nat) : Writes (initial s).mem (called s k).mem (physical dst) 16 :=
  (Writes.store (initial s).mem (physical dst) 8 0).widen (Nat.le_refl _) (by omega)

theorem setupRun (h : Ready s lo k) :
    Early.run testPC (shifted s k) check imageBank = some (Resolve.entry,called s k) := by
  have mask : Buddy.size k + (-1) &&& s.regs.get 11 = 0 := by
    rw [h.base,← BitVec.sub_eq_add_neg]
    exact alignedMask h.small h.aligned
  have slot : Has (initial s).mem (physical dst) 8 :=
    (pushWrites s).has (h.space (by decide +kernel))
  apply Instruction.link (ops := checkOps) (by kernel_rfl)
  unfold checkOps shifted Early.State.set
  erw [Steps.addi (Buddy.size k + (-1)),Segment.mask 0 (by exact mask),
    Segment.store (op := .sd) (va := dst) (by decide +kernel) slot 0,
    branch (dest := (rv_next% entry [225])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    move (BitVec.ofNat 64 k) (by exact h.order),Steps.addi dst,
    M0.Runtime.Metadata.Borrow.call Resolve.entry]
  erw [RegMap.set_set_same,RegMap.set_set_same]
  rfl

theorem output (space : Walk.StackSpace s.mem) : Resolve.Output dst s.mem :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    Borrow.Segment.narrow (space (by decide +kernel)) (by decide),
    Borrow.Segment.narrow (space (by decide +kernel)) (by decide),space (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem ready {b : BootConfig} (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) : Resolve.Ready b (called s k) dst lo resumePC := by
  have push := pushWrites s
  have mask := maskWrites s k
  refine ⟨rfl,by decide +kernel,rfl,h.base,f.aligned,⟨?_,?_⟩,
    output (s := called s k) (fun hit => mask.has (push.has (h.space hit)))⟩
  · exact mask.keep (push.keep pub.beginAt (by decide +kernel)) (by decide +kernel)
  · exact mask.keep (push.keep pub.endAt (by decide +kernel)) (by decide +kernel)

def resolved (s : State) (lo : PAddr) :=
  ((((s.set 10 0).set 9 (Unused.cursor lo)).set 11 (Slot.va lo 5)).set 12 (-1))

theorem resumeRun (spAt : t.regs.get 2 = sp) (hit : Resolve.Found t.mem dst lo) :
    Early.run resumePC t resume imageBank = some (exitPC,resolved t lo) := by
  apply Instruction.link (ops := resumeOps) (by kernel_rfl)
  unfold resumeOps
  erw [load (op := .lbu) (x := 0) hit.1 (congrArg (·+16) spAt),
    branch (dest := (rv_next% entry [240])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    load (op := .ld) (x := Unused.cursor lo) hit.2 (congrArg (·+24) spAt),
    Steps.addi (Slot.va lo 5),literal (-1)]
  rfl

end M0.Runtime.FrameAllocator.Insert
