import M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue.Spec

/-! Only registers x1, x8, x9 and x18 through x20 are spilled.
Their values can be recovered independently of later argument setup. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

def savedState (s : State) (n : Nat) : State :=
  let r := s.regs.set 2 (Stack.addr n)
  ⟨r,install s.mem (assignments r slots)⟩

def result (s : State) (n : Nat) := (savedState s n).set 9 (s.regs.get 11)

theorem area (room : Room n) : Slots.Area n 48 48 slots :=
  Slots.area _ _ _ _ room.aligned (by have := room.upper; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem saveRun (h : Ready s n) :
    Early.run entry s spills imageBank = some (movePC,savedState s n) := by
  have adj : s.regs.get 2 + (-96) = Stack.addr n := by
    rw [h.stack,← Stack.plus,BitVec.add_assoc]
    exact BitVec.add_zero _
  have cells := StackStores.ready (assignments (s.regs.set 2 (Stack.addr n)) slots)
    h.space (area h.room).ready
  apply Instruction.link (ops :=
    ⟨entry,savePC,.core (.simple (.addi 2 2 (-96)))⟩ :: (storeOps savePC slots ++ [])) (by kernel_rfl)
  erw [PadIntegral.adjust (Stack.addr n) (by exact adj),Borrow.push cells]
  rfl

theorem execute (h : Ready s n) :
    Early.run entry s prologue imageBank = some (Read.entry,result s n) := by
  apply Early.run_chain (saveRun h)
  apply Instruction.link (ops := rv_ops% move) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 11)]
  rfl

theorem post (h : Ready s n) : Post s (result s n) n := by
  have mem := area h.room
  have writes : Writes s.mem (result s n).mem (base n) 48 :=
    StackStores.footprint _ (assignments (s.regs.set 2 (Stack.addr n)) slots) _ _ mem.bounds
  refine ⟨rfl,rfl,?_,StackStores.spill s.regs (Stack.addr n) slots h.space mem.ready mem.apart
    (by decide +kernel),writes,fun ok => writes.has (h.space ok)⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [result,savedState,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,
    ite_eq_right hk.2]

theorem Saved.keep (room : Room n) {r : RegMap} {m' : Memory}
    (saved : Saved n r m) (writes : Writes m m' (physical (Stack.addr n + 24)) 24) :
    Saved n r m' := by
  have lower : (physical (Stack.addr n + 24)).toNat = initStackPA.toNat + (n+24) := by
    rw [show Stack.addr n + 24 = Stack.addr (n+24) from Stack.plus n 24]
    have := room.aligned
    have := room.upper
    exact (Slots.slot (n+24) (by omega) (by omega)).2
  have start : (physical (Stack.addr n + 48)).toNat = initStackPA.toNat + (n+48) :=
    (area room).start
  intro c hit
  have bound : (physical (Stack.addr n + 48)).toNat ≤
      (physical (Stack.addr n + c.2.signExtend 64)).toNat :=
    (of_decide_eq_true (List.all_eq_true.mp (area room).bounds _ (List.mem_map_of_mem hit))).1
  exact ⟨(saved c hit).1,writes.keep (saved c hit).2 (.inl (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue
