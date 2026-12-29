import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Take.Spec
import M0.Runtime.Metadata.Borrow.Proof
import M0.Runtime.Metadata.Borrow.Captured.Pool
import M0.Runtime.Metadata.StackStores
import Batteries.Tactic.OpenPrivate

/-! The thirteen save slots have the same physical addresses as in
frame::meta::init. Eight full-length SD instructions are followed by
five compressed C.SDSP instructions. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Allocation Metadata Metadata.Borrow Pools
open PadIntegral (move adjust core literal)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

def rebased (x : Reg × BitVec 12) := (x.1,x.2+224)
def slots := Caller.callee.map rebased
def slot (x : Reg × BitVec 12) := stack + (rebased x).2.signExtend 64
def pushed (r : RegMap) := (called r).set 2 stack
def spills (r : RegMap) := assignments (pushed r) slots
def setup (s : State) : State :=
  ⟨((pushed s.regs).set 10 KA.allocator).set 11 1,install s.mem (spills s.regs)⟩

def prefixOps : List Instruction := rv_ops% callerCode
def baseOps : List Instruction := rv_ops% base
def ops : List Instruction :=
  prefixOps ++ ((⟨callee,rv_next% callee [1],.core (.simple (.addi 2 2 frameShift))⟩ : Instruction) ::
    (storeOpsAt 4 (rv_next% callee [1]) (slots.take 8) ++
      (storeOps (rv_next% callee [9]) (slots.drop 8) ++ baseOps)))

theorem decoded : prologue.map Site.instruction = ops := by kernel_rfl

variable {s : State} {a : Arena} {low high : PAddr}

theorem slotOK {x} (hit : x ∈ Caller.callee) :
    legal (slot x) 8 imageBank = true ∧ physical (slot x) = Caller.addr x ∧ x.1 ≠ 2 := by
  have all : Caller.callee.all (fun x => decide (legal (slot x) 8 imageBank = true ∧
      physical (slot x) = Caller.addr x ∧ x.1 ≠ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all x hit)

theorem locations (r : RegMap) : (spills r).map Prod.fst = Caller.callee.map slot := by
  simp only [spills,assignments,slots,List.map_map,Function.comp_def]
  rfl

theorem prepared (h : Ready s a low high) : CanStore s.mem (spills s.regs) := by
  unfold CanStore
  rw [locations]
  intro v hit
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨ok,eq,_⟩ := slotOK mem
  exact ⟨ok,eq.symm ▸ h.slots _ mem⟩

theorem setupRun (h : Ready s a low high) :
    Early.run entry s prologue imageBank = some (lockPC,setup s) := by
  apply Instruction.link decoded
  have ready := prepared h
  have pair := CanStore.split (us := assignments (pushed s.regs) (slots.take 8))
    (vs := assignments (pushed s.regs) (slots.drop 8)) ready
  have split : spills s.regs = assignments (pushed s.regs) (slots.take 8) ++
      assignments (pushed s.regs) (slots.drop 8) := by
    simp only [spills,assignments,← List.map_append,List.take_append_drop]
  unfold setup
  rw [split,install_append]
  simp only [ops,prefixOps,List.cons_append,List.nil_append]
  erw [move (s.regs.get 10),move (s.regs.get 11),M0.Runtime.Metadata.Borrow.call callee,
    RegMap.set_set_same,adjust stack (by exact congrArg (· + frameShift) h.sp),
    pushAt 4 pair.1,push pair.2]
  unfold baseOps
  erw [core 10 (PcRel.upper basePC KA.allocator),core 10 KA.allocator,RegMap.set_set_same,literal 1]
  rfl

theorem setupWrites (s : State) : Writes s.mem (setup s).mem Caller.first 104 :=
  StackStores.footprint s.mem (spills s.regs) Caller.first 104

theorem setupFields (h : Ready s a low high) :
    Fields a (setup s).mem low 0 high metaFrame :=
  Captured.Pool.moveFields h.fields (setupWrites s)

theorem setupSaved (h : Ready s a low high) : Saved (called s.regs) (setup s).mem := by
  have distinct : ((spills s.regs).map Prod.fst).Pairwise Borrow.disjoint := by
    rw [locations]
    decide +kernel
  intro x hit
  obtain ⟨_,loc,diff⟩ := slotOK hit
  have mem : (slot x,(pushed s.regs).get x.1) ∈ spills s.regs :=
    List.mem_map_of_mem (List.mem_map_of_mem hit)
  have wrote := saved (prepared h) distinct _ mem
  change Report.Word (setup s).mem (physical (slot x)) 8 ((pushed s.regs).get x.1) at wrote
  rw [loc] at wrote
  simpa only [pushed,RegMap.set,RegMap.get,ite_eq_right diff] using wrote

theorem Saved.keep {r : RegMap} {m t : Memory} {p : PAddr} {k : Nat}
    (save : Saved r m) (w : Writes m t p k)
    (sep : apart p k Caller.first 104 := by decide +kernel) : Saved r t := by
  intro x hit
  obtain ⟨start,stop⟩ := Caller.savedRange hit
  exact w.keep (save _ hit) (sep.imp (fun a => Nat.le_trans a start) (fun b => Nat.le_trans stop b))

end M0.Runtime.FrameAllocator.Take
