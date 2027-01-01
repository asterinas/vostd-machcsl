import M0.Runtime.Kspace.Table.Cursor.New.Return.Area
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! The eight uncompressed stores at t0 are a standard spill with
a different base register and instruction stride. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {source lo hi rank : PAddr} {m n : Memory}

def copied (s : State) (d : Nat) : State := ⟨s.regs,install s.mem (first s.regs d)⟩

def tagged (s : State) (d : Nat) : State :=
  let x := Stack.addr d + 327
  ⟨s.regs.set 10 x,put (physical (output d + 64)) 8 x (copied s d).mem⟩

theorem copiedWord (h : ReadyAt s r d source lo hi rank) (i : Nat)
    (al : i % 8 = 0) (size : i + 8 ≤ 240) {v}
    (read : Read imageBank s.mem (sp d + BitVec.ofNat 64 i) 8 v) :
    Read imageBank (copied s d).mem (sp d + BitVec.ofNat 64 i) 8 v := by
  have upper := (h.layout.slot i al size).2
  have startAt := start h.layout
  have depth := h.layout.depth
  refine ⟨read.1,preserve _ read.2 ?_⟩
  intro c hit
  have mem : c ∈ words s.regs d source lo hi := List.mem_append_left _ hit
  have bound := of_decide_eq_true (List.all_eq_true.mp (within h.layout s.regs source lo hi) _
    (List.mem_map_of_mem mem))
  exact .inr (Nat.le_trans (by omega) bound.1)

theorem copyRun (h : ReadyAt s r d source lo hi rank) :
    Early.run entry s copy imageBank = some (tokenPC,copied s d) := by
  have eq : assignmentsAt 5 s.regs locks = first s.regs d := by
    unfold assignmentsAt first
    rw [h.dest]
  have can : CanStore s.mem (assignmentsAt 5 s.regs locks) := by
    rw [eq]
    exact (CanStore.split (us := first s.regs d) (vs := last d source lo hi)
      (cells h.layout s.regs source lo hi h.space)).1
  apply Instruction.link (ops := storeOpsFor 5 4 entry locks ++ []) (by kernel_rfl)
  erw [writeAt 5 4 (xs := locks) can,eq]
  rfl

theorem tailSlots (h : ReadyAt s r d source lo hi rank) : CanStore (copied s d).mem (last d source lo hi) :=
  (CanStore.split (us := first s.regs d) (vs := last d source lo hi)
    (cells h.layout s.regs source lo hi h.space)).2

theorem tokenRun (h : ReadyAt s r d source lo hi rank) :
    Early.run tokenPC (copied s d) token imageBank = some (locationPC,tagged s d) := by
  have read := copiedWord h 48 (by decide) (by decide) h.locals.token
  have dest : s.regs.get 5 + 64 = output d + 64 := congrArg (· + 64) h.dest
  have slot := tailSlots h (output d + 64) List.mem_cons_self
  apply Instruction.link (ops := rv_ops% token) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := Stack.addr d + 327) read
      (by exact congrArg (· + 48) h.stack),
    Segment.store (op := .sd) (va := output d + 64) slot.1 slot.2 (Stack.addr d + 327)
      (by exact dest)]
  rfl

theorem locationWord (h : ReadyAt s r d source lo hi rank) :
    Read imageBank (tagged s d).mem (sp d + 56) 8 source := by
  have read := copiedWord h 56 (by decide) (by decide) h.locals.location
  have slot : (physical (sp d + 56)).toNat = initStackPA.toNat + (d-240+56) :=
    (h.layout.slot 56).2
  have dest : (physical (output d + 64)).toNat = initStackPA.toNat + (d+208+64) := by
    exact (short h.layout 64 (by decide)).2.2
  exact ⟨read.1,(Writes.store (copied s d).mem (physical (output d + 64)) 8
    (Stack.addr d + 327)).keep read.2 (.inr (by omega))⟩

end M0.Runtime.Kspace.Table.Cursor.New.Return
