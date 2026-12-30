import M0.Runtime.Kspace.Table.Cursor.Find.Index
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! At level four the cursor either stops at the root or computes
both indices and the load address of a shared root slot. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open PadIntegral (branch)
open Pool.Transfer.Caller (andi)

theorem testAt {stop : Bool} (top : s.regs.get 20 = 4)
    (take : bcond .BGEU (s.regs.get 21) 4 = stop) :
    Early.run entry s test imageBank =
      some (if stop then rootPC else comparePC,s.set 11 4) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [andi 4 (by change s.regs.get 20 &&& 255 = _; rw [top]; rfl),
    branch (dest := rootPC) stop (by decide +kernel)
      (by exact take)
      (by kernel_rfl)]
  split <;> rfl

theorem testRun (h : Ready s root limit) :
    Early.run entry s test imageBank =
      some (if wide limit then rootPC else comparePC,s.set 11 4) :=
  testAt h.top (by rw [h.order]; exact compare limit)

def stayed (s : State) := (s.set 11 4).set 10 0

theorem stayRun (h : Ready s root limit) :
    Early.run rootPC (s.set 11 4) rootPath imageBank = some (exitPC,stayed s) := by
  apply Instruction.link (ops := rv_ops% rootPath) (by kernel_rfl)
  erw [andi 0 (by change s.regs.get 10 &&& 1 = _; rw [h.empty]; rfl),
    branch (dest := exitPC) true (by decide +kernel) rfl (by kernel_rfl)]
  rfl

/-- Both endpoints of the half-open interval lie under one PTE.
The high index uses the last included byte. -/
structure Shared (s : State) (root : PAddr) (i : Nat) (stop : Bool) : Prop where
  top : s.regs.get 20 = 4
  down : bcond .BGEU (s.regs.get 21) 4 = false
  lock : bcond .BGEU (s.regs.get 21) 3 = stop
  base : s.regs.get 26 = direct 0
  mask : s.regs.get 23 = Setup.ppnMask
  table : s.regs.get 9 = root
  empty : s.regs.get 10 = 0
  bound : i < 512
  start : index (s.regs.get 19) = BitVec.ofNat 64 i
  last : index (s.regs.get 24) = BitVec.ofNat 64 i

variable {i : Nat} {stop : Bool}

theorem Ready.shared (h : Ready s root limit) (small : wide limit = false) :
    Shared s root 256 true := by
  refine ⟨h.top,?_,?_,h.base,h.mask,h.table,h.empty,by decide,?_,?_⟩
  · rw [h.order,compare,small]
  · rw [h.order,level,small]; rfl
  · rw [h.start]; kernel_rfl
  rw [h.last]
  exact narrow h.range small

def located (s : State) (root : PAddr) (i : Nat) : State :=
  let q := (((s.set 11 4).set 12 32).set 12 36).set 12 39
  let q := (q.set 13 (s.regs.get 19 >>> 39)).set 12 (s.regs.get 24 >>> 39)
  let q := (q.set 18 (BitVec.ofNat 64 i)).set 12 (BitVec.ofNat 64 i)
  ((q.set 12 (direct root)).set 13 (BitVec.ofNat 64 (8 * i))).set 12 (wordAt (direct root) i)

theorem locateRun (h : Shared s root i stop) :
    Early.run comparePC (s.set 11 4) locate imageBank = some (loadPC,located s root i) := by
  have va : s.regs.get 9 + s.regs.get 26 = direct root := by
    rw [h.table,h.base,BitVec.add_comm]
    rfl
  have scale : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    have := h.bound
    omega
  have same : bcond .BNE (BitVec.ofNat 64 i) (BitVec.ofNat 64 i) = false :=
    Bool.eq_false_iff.mpr (fun h => bne_iff_ne.mp h rfl)
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Segment.shl 32 (by change s.regs.get 20 <<< 3 = _; rw [h.top]; rfl),
    Segment.add 36 (by change 32 + s.regs.get 20 = _; rw [h.top]; rfl),Steps.addi 39,
    Steps.alu (s.regs.get 19 >>> 39) (by rfl),Steps.alu (s.regs.get 24 >>> 39) (by rfl),
    andi (BitVec.ofNat 64 i) (by exact h.start),andi (BitVec.ofNat 64 i) (by exact h.last),
    branch (dest := rootPC) false (by decide +kernel) (by exact same) (by kernel_rfl),
    Segment.add (direct root) (by exact va),Segment.shl (BitVec.ofNat 64 (8 * i)) (by exact scale),
    Segment.add (wordAt (direct root) i)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Find
