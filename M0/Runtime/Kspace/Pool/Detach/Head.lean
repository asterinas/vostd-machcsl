import M0.Code.Project
import M0.Runtime.Kspace.Pool.Detach.Code
import M0.Runtime.Kspace.Pool.Detach.State
import M0.Runtime.FrameAllocator.PushFront.More.Head

/-! Address the chosen list, fetch its head, and replace the bucket's
head pointer with the successor. The backlink must be zero, so the
branch to another predecessor's descriptor cannot occur. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read move branch)
open Lists (front)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}

variable (src : Target)

theorem loadRun (h : Ready b s req k a xs id base cap) (nz : Unused.cursor a ≠ 0) :
    Early.run src.entry s src.header imageBank = some (src.prevPC, loaded base s k a) := by
  have read : Read imageBank s.mem (Insertion.bucketVA base k + 0) 8 (Unused.cursor a) :=
    ⟨h.table.legalAt k h.small 0,h.bucket.head⟩
  have skip : bcond .BEQ (Unused.cursor a) 0 = false := by
    have ne : Unused.cursor a ≠ 0#64 := nz
    simp [bcond,ne]
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Remove.header) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.header) (by kernel_rfl)
  all_goals erw [Segment.shl (BitVec.ofNat 64 k <<< 5) (by exact congrArg (fun x : PAddr => x <<< (5 : Nat)) h.selected),
    Segment.add (Insertion.bucketVA base k) (by exact congrArg (· + (BitVec.ofNat 64 k <<< 5)) h.set),
    PadIntegral.load (op := .ld) read]
  case shared =>
    erw [branch (dest := rv_pc% KA.globalAllocChunk [185]) false (by decide +kernel)
      (by exact skip) (by kernel_rfl)]
    rfl
  case hart =>
    erw [branch (dest := rv_pc% KA.localAllocChunk [185]) false (by decide +kernel)
      (by exact skip) (by kernel_rfl)]
    rfl

theorem replaceRun (p : Plan b) (cov : Descriptor.covered b) (h : Ready b s req k a xs id base cap) :
    Early.run src.replacePC (peeked base s k a xs) src.replaceHead imageBank =
      some (src.backEntry xs,pointed base s k a xs) := by
  have skip : bcond .BEQ (front xs) 0 = xs.isEmpty := by
    cases xs with
    | nil => rfl
    | cons y ys =>
      have ne : Unused.cursor y ≠ 0#64 := PushFront.More.cursor_ne p cov h.bucket.chain.2.1.frame
      simp [front,bcond,ne]
  let one := src.onePC
  let sh := src.shiftPC
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Remove.replaceHead) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.replaceHead) (by kernel_rfl)
  all_goals unfold peeked State.set
  all_goals erw [move (Insertion.bucketVA base k),
    branch (dest := one) true (by decide +kernel) (by rfl) (by rfl),
    PadIntegral.core 13 1,
    Segment.store (op := .sd) (h.table.legalAt k h.small 0) ⟨_,h.bucket.head⟩ (front xs),
    move (Insertion.bucketVA base k),
    branch (dest := sh) xs.isEmpty (by decide +kernel) (by exact skip) (by rfl)]
  all_goals cases xs <;> rfl

theorem moveRun (base : PAddr) (s : State) (k : Nat) (a y : PAddr) (ys : List PAddr) :
    Early.run src.morePC (pointed base s k a (y::ys)) (src.more ++ src.shift) imageBank =
      some (src.backPC,shifted base s k a (y::ys)) := by
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (Remove.more ++ Remove.shift)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (Hart.more ++ Hart.shift)) (by kernel_rfl)
  all_goals
    unfold pointed
    erw [move (Unused.cursor y),Segment.shl (1 <<< 51)]
    rfl

theorem tailRun (base : PAddr) (s : State) (k : Nat) (a : PAddr) :
    Early.run src.shiftPC (pointed base s k a []) src.shift imageBank =
      some (src.backPC,shifted base s k a []) := by cases src <;> kernel_rfl

end M0.Runtime.Kspace.Pool.Detach
