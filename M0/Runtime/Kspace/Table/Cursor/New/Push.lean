import M0.Runtime.Kspace.Table.Cursor.New.Layout
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Spill the callee saves and argument pointers. The order check
accepts locking levels one through four independently of the interval. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)
open PadIntegral (core move literal branch)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

variable {source rank lo hi : PAddr}

structure CheckArgs (s : State) (d : Nat) (source rank lo hi : PAddr) : Prop where
  layout : Layout d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  location : s.regs.get 13 = source
  token : s.regs.get 12 = Stack.addr d + 327
  order : s.regs.get 15 = rank
  interval : s.regs.get 14 = Stack.addr d + 32
  first : Word s.mem (physical (Stack.addr d + 32)) 8 lo
  last : Word s.mem (physical (Stack.addr d + 40)) 8 hi
  valid : rank = 1 ∨ rank = 2 ∨ rank = 3 ∨ rank = 4
  forward : lo.ult hi = true
  upper : (direct 0 + (-1)).ult lo = true
  aligned : lo.toNat % 4096 = 0 ∧ hi.toNat % 4096 = 0

theorem Ready.checkArgs (h : Ready s root limit d) :
    CheckArgs s d Cursor.location (level limit) (direct 0) (direct limit) := by
  refine ⟨h.layout,h.space,h.stack,h.location,h.token,h.order,h.interval,h.first,h.last,
    ?_,h.range.forward,by decide +kernel,by decide +kernel,?_⟩
  · unfold level
    split <;> decide +kernel
  rw [h.range.endAt]
  have := h.range.aligned
  omega

def pushed (s : State) (d : Nat) := Callee.Frame.pushed sizeBytes (sp d) s

def spilled (s : State) (d : Nat) (source : PAddr) : State :=
  ⟨(pushed s d).regs,install (pushed s d).mem (head d source)⟩

def testing (s : State) (d : Nat) (source rank : PAddr) : State :=
  let r := (spilled s d source).regs.set 12 (rank + (-1))
  ⟨(r.set 12 (rank + (-1))).set 13 4,(spilled s d source).mem⟩

theorem pushRun (h : CheckArgs s d source rank lo hi) :
    Early.run entry s prologue imageBank = some (spillPC,pushed s d) := by
  have adjust : s.regs.get 2 + (-sizeBytes).signExtend 64 = sp d := by
    rw [h.stack]
    rw [show (-sizeBytes).signExtend 64 = -BitVec.ofNat 64 240 by decide +kernel]
    exact Stack.minus h.layout.depth
  exact Callee.Frame.run (by kernel_rfl) adjust h.space h.layout.frame

theorem pushEdits (h : CheckArgs s d source rank lo hi) :
    Writes s.mem (pushed s d).mem (Callee.Frame.first sizeBytes (sp d)) 104 :=
  Callee.Frame.footprint _ h.layout.frame

theorem Layout.slot (layout : Layout d) (i : Nat) (al : i % 8 = 0 := by decide)
    (hi : i+8 ≤ 240 := by decide) :
    Slots.valid (sp d + BitVec.ofNat 64 i) ∧
      (physical (sp d + BitVec.ofNat 64 i)).toNat = initStackPA.toNat + (d-240 + i) := by
  rw [sp,Stack.plus]
  have := layout.room.aligned
  have := layout.depth
  have := layout.room.upper
  exact Slots.slot _ (by omega) (by omega)

theorem spillRun (h : CheckArgs s d source rank lo hi) :
    Early.run spillPC (pushed s d) spill imageBank = some (orderPC,spilled s d source) := by
  have loc := h.layout.slot 56
  have tok := h.layout.slot 48
  have space : Walk.StackSpace (pushed s d).mem := fun ok => (pushEdits h).has (h.space ok)
  have edit := Writes.store (pushed s d).mem (physical (sp d + 56)) 8 source
  apply Instruction.link (ops := rv_ops% spill) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 56) loc.1.1 (space loc.1.2)
      source (by rfl) (by exact h.location),
    Segment.store (op := .sd) (va := sp d + 48) tok.1.1 (edit.has (space tok.1.2))
      (Stack.addr d + 327) (by rfl) (by exact h.token)]
  rfl

theorem testRun (h : CheckArgs s d source rank lo hi) :
    Early.run orderPC (spilled s d source) order imageBank = some (intervalPC,testing s d source rank) := by
  have mask : (rank + (-1)) &&& 255 = rank + (-1) := by
    rcases h.valid with rfl | rfl | rfl | rfl <;> decide +kernel
  have valid : bcond .BGEU (rank + (-1)) 4 = false := by
    rcases h.valid with rfl | rfl | rfl | rfl <;> decide +kernel
  apply Instruction.link (ops := rv_ops% order) (by kernel_rfl)
  erw [Steps.addi (rank + (-1)) (by exact congrArg (· + (-1)) h.order),
    Caller.andi (rank + (-1)) (by exact mask),literal 4,
    branch (dest := rv_pc% KA.cursorNew [295]) false (by decide +kernel) (by exact valid)
      (by kernel_rfl)]
  rfl

theorem testingEdits (h : CheckArgs s d source rank lo hi) :
    Writes s.mem (testing s d source rank).mem (fromPA d) 240 := by
  have start := h.layout.base
  have last := h.layout.top
  have addr : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-240+8) :=
    h.layout.localArea.start
  have := h.layout.depth
  have part : Writes (pushed s d).mem (spilled s d source).mem (physical (sp d + 8)) 56 :=
    StackStores.footprint _ (head d source) _ _ (by
      have bound := h.layout.localArea.bounds
      simp only [positions,head,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
        Bool.and_eq_true] at bound ⊢
      exact ⟨bound.1,bound.2.1,True.intro⟩)
  exact ((pushEdits h).widen (by omega) (by omega)).trans (part.widen (by omega) (by omega))

end M0.Runtime.Kspace.Table.Cursor.New
