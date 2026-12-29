import M0.Code.Advance
import M0.Runtime.Kspace.Record.Spec
import M0.Layout.PcRel
import Batteries.Tactic.OpenPrivate

/-! Spill ra and s0 through s9, then load the live logging threshold.
The two segment endpoints are moved into s1 and s2 before logging. -/
namespace M0.Runtime.Kspace.Record
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read move adjust branch core literal load)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

def rebase (x : Reg × BitVec 12) := (x.1,x.2 + (FrameMeta.metaSP-stack).setWidth 12)
def slots := spilled.map rebase
def slot (x : Reg × BitVec 12) := stack + (rebase x).2.signExtend 64
def pushed (r : RegMap) :=
  (((r.set 10 (r.get 8)).set 11 (r.get 9)).set 1 returnPC).set 2 stack
def spills (r : RegMap) := assignments (pushed r) slots
def savedMem (s : State) := install s.mem (spills s.regs)
def checked (r : RegMap) :=
  let t := ((pushed r).set 18 (r.get 9)).set 11 (PcRel.upper (rv_next% testPC [1]) KA.logLevel)
  ((t.set 12 8).set 11 6).set 9 (r.get 8)

def callerOps : List Instruction := rv_ops% caller
def testOps : List Instruction := rv_ops% test
def start := caller ++ save ++ test
def startOps : List Instruction :=
  callerOps ++ ((⟨callee,rv_next% callee [1],.core (.simple (.addi 2 2 frameShift))⟩ : Instruction) ::
    (storeOps (rv_next% callee [1]) slots ++ testOps))

theorem startDecoded : start.map Site.instruction = startOps := by kernel_rfl

variable {s : State}

theorem locations (r : RegMap) : (spills r).map Prod.fst = spilled.map slot := by
  simp only [spills,assignments,slots,List.map_map,Function.comp_def]
  rfl

theorem slotOK {x} (hit : x ∈ Caller.callee) :
    legal (slot x) 8 imageBank = true ∧ physical (slot x) = Caller.addr x ∧
      x.1 ≠ 2 ∧ x.1 ≠ 10 ∧ x.1 ≠ 11 := by
  have all : Caller.callee.all (fun x => decide (legal (slot x) 8 imageBank = true ∧
      physical (slot x) = Caller.addr x ∧ x.1 ≠ 2 ∧ x.1 ≠ 10 ∧ x.1 ≠ 11)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all x hit)

theorem prepared (h : Ready s) : CanStore s.mem (spills s.regs) := by
  unfold CanStore
  rw [locations]
  intro v hit
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
  have orig := List.mem_of_mem_take mem
  obtain ⟨ok,eq,_⟩ := slotOK orig
  exact ⟨ok,eq.symm ▸ h.slots x orig⟩

theorem writes (s : State) : Writes s.mem (savedMem s) Caller.first 104 :=
  StackStores.footprint s.mem (spills s.regs) Caller.first 104

private theorem savedValue {r : RegMap} {x : Reg × BitVec 12}
    (hit : x ∈ Caller.callee) :
    (pushed r).get x.1 = (r.set 1 returnPC).get x.1 := by
  obtain ⟨_,_,d₂,d₁₀,d₁₁⟩ := slotOK hit
  simp only [pushed,RegMap.set,RegMap.get,ite_eq_right d₂,ite_eq_right d₁₀,ite_eq_right d₁₁]

private def writtenBytes := 8 * spilled.length
private def firstWrite := Caller.first + BitVec.ofNat 64 (8 * Caller.callee.length - writtenBytes)

theorem savedSlots (h : Ready s) : Take.Saved (s.regs.set 1 returnPC) (savedMem s) := by
  have distinct : ((spills s.regs).map Prod.fst).Pairwise Borrow.disjoint := by
    rw [locations]
    decide +kernel
  intro x hit
  by_cases live : x ∈ spilled
  case neg =>
    have tail : Caller.callee.all (fun y => decide (y ∉ spilled →
        y.1 ≠ 1 ∧ apart firstWrite writtenBytes (Caller.addr y) 8)) = true := by decide +kernel
    have ⟨ne,sep⟩ := (of_decide_eq_true (List.all_eq_true.mp tail x hit)) live
    have edits := StackStores.footprint s.mem (spills s.regs) firstWrite writtenBytes
    simp only [RegMap.get,RegMap.set,ite_eq_right ne]
    exact edits.keep (h.untouched x hit live) sep
  have loc := (slotOK hit).2.1
  have mem : (slot x,(pushed s.regs).get x.1) ∈ spills s.regs :=
    List.mem_map_of_mem (List.mem_map_of_mem live)
  have wrote := saved (prepared h) distinct _ mem
  change Report.Word (savedMem s) (physical (slot x)) 8 ((pushed s.regs).get x.1) at wrote
  rw [← loc,← savedValue hit]
  exact wrote

theorem startRun (h : Ready s) :
    Early.run entry s start imageBank = some (bodyPC,⟨checked s.regs,savedMem s⟩) := by
  have word : Read imageBank (savedMem s) KA.logLevel 1 8 :=
    ⟨by decide +kernel,(writes s).keep h.level (by decide +kernel)⟩
  apply Instruction.link startDecoded
  simp only [startOps,callerOps,List.cons_append,List.nil_append]
  erw [move (s.regs.get 8),move (s.regs.get 9),M0.Runtime.Metadata.Borrow.call callee,
    RegMap.set_set_same,adjust stack (by exact congrArg (· + frameShift) h.sp),push (prepared h)]
  unfold testOps
  erw [move (s.regs.get 9),core 11 (PcRel.upper (rv_next% testPC [1]) KA.logLevel),
    load (op := .lb) word (by kernel_rfl),
    literal 6,move (s.regs.get 8),
    branch (dest := exitPC) false (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Record
