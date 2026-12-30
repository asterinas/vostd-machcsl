import M0.Runtime.Kspace.Table.Cursor.Find.Index
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! At level four the cursor either stops at the root or computes
both indices and the load address of the first kernel slot. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open PadIntegral (branch)
open Pool.Transfer.Caller (andi)

theorem testRun (h : Ready s root limit) :
    Early.run entry s test imageBank =
      some (if wide limit then rootPC else comparePC,s.set 11 4) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [andi 4 (by change s.regs.get 20 &&& 255 = _; rw [h.top]; rfl),
    branch (dest := rootPC) (wide limit) (by decide +kernel)
      (by change bcond .BGEU (s.regs.get 21) 4 = _; rw [h.order]; exact compare limit)
      (by kernel_rfl)]
  split <;> rfl

def stayed (s : State) := (s.set 11 4).set 10 0

theorem stayRun (h : Ready s root limit) :
    Early.run rootPC (s.set 11 4) rootPath imageBank = some (exitPC,stayed s) := by
  apply Instruction.link (ops := rv_ops% rootPath) (by kernel_rfl)
  erw [andi 0 (by change s.regs.get 10 &&& 1 = _; rw [h.empty]; rfl),
    branch (dest := exitPC) true (by decide +kernel) rfl (by kernel_rfl)]
  rfl

def located (s : State) (root limit : PAddr) : State :=
  let q := (((s.set 11 4).set 12 32).set 12 36).set 12 39
  let q := (q.set 13 (direct 0 >>> 39)).set 12 ((direct limit + (-1)) >>> 39)
  let q := (q.set 18 256).set 12 256
  ((q.set 12 (direct root)).set 13 2048).set 12 (wordAt (direct root) 256)

theorem locateRun (h : Ready s root limit) (small : wide limit = false) :
    Early.run comparePC (s.set 11 4) locate imageBank = some (loadPC,located s root limit) := by
  have va : s.regs.get 9 + s.regs.get 26 = direct root := by
    rw [h.table,h.base,BitVec.add_comm]
    rfl
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Segment.shl 32 (by change s.regs.get 20 <<< 3 = _; rw [h.top]; rfl),
    Segment.add 36 (by change 32 + s.regs.get 20 = _; rw [h.top]; rfl),Steps.addi 39,
    Steps.alu (direct 0 >>> 39) (by change s.regs.get 19 >>> 39 = _; rw [h.start]),
    Steps.alu ((direct limit + (-1)) >>> 39)
      (by change s.regs.get 24 >>> 39 = _; rw [h.last]),
    andi 256 (by kernel_rfl),andi 256 (by exact narrow h.range small),
    branch (dest := rootPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    Segment.add (direct root) (by exact va),Segment.shl 2048,
    Segment.add (wordAt (direct root) 256)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Find
