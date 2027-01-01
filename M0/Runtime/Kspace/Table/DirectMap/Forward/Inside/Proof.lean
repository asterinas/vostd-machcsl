import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Spec
import M0.Runtime.Kspace.Table.DirectMap.Forward

/-! The machine shifts the next virtual address by nine times the
current level plus three, and tests its low nine bits. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 420000

variable {s t : State} {base sp start : PAddr} {l : Page} {g : Page}

def checkPC := rv_pc% KA.moveForward [25]
def setup := rv_sites% KA.tableAdvanceSnapshot [loopPC,checkPC]
def test := rv_sites% KA.tableAdvanceSnapshot [checkPC,popPC]

def configured (s : State) (base : PAddr) (l g : Page) :=
  let t := (s.set 12 (l.factor + 3)).set 16 (l.tag <<< 4)
  let t := (t.set 14 (0 - g.tag)).set 16 ((l.tag <<< 4) + base)
  let t := (t.set 15 (l.tag + 1)).set 16 ((l.tag <<< 4) + base + (-16))
  (t.set 17 3).set 5 1

def checked (s : State) (l : Page) (position : PAddr) :=
  let shifted := Check.shiftedLevel l position
  (s.set 13 shifted).set 13 (shifted &&& 511)

def probed (s : State) (base start : PAddr) (l g : Page) :=
  checked (configured s base l g) l (advanceAt start l)

theorem setupRun (cur : s.regs.get 10 = base) (level : s.regs.get 15 = l.tag)
    (held : s.regs.get 13 = g.tag) (f : s.regs.get 12 = l.factor) :
    Early.run loopPC s setup imageBank = some (checkPC,configured s base l g) := by
  have add : (l.tag <<< 4) + s.regs.get 10 = (l.tag <<< 4) + base := by rw [cur]
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Steps.addi (l.factor + 3) (by exact congrArg (· + 3) f),
    Segment.shl (l.tag <<< 4) (by exact congrArg (fun x : PAddr => x <<< 4) level),
    Steps.sub (0 - g.tag) (by exact congrArg (0 - ·) held),
    Segment.add ((l.tag <<< 4) + base) (by exact add),Steps.addi (l.tag + 1) (by exact congrArg (· + 1) level),
    Steps.addi ((l.tag <<< 4) + base + (-16)),PadIntegral.literal 3,PadIntegral.literal 1]
  rfl

/-- Re-entering at the shift tests the same position at the next level. -/
theorem testRun {position : PAddr} {jump : Bool}
    (val : s.regs.get 11 = position) (amount : s.regs.get 12 = l.factor + 3)
    (take : bcond .BNE (Check.shiftedLevel l position &&& 511) 0 = jump) :
    Early.run checkPC s test imageBank =
      some (if jump then writePC else popPC,checked s l position) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Steps.alu (Check.shiftedLevel l position) (by
      change s.regs.get 11 >>> Sail.BitVec.extractLsb (s.regs.get 12) 5 0 = _
      rw [val,amount]
      rfl),
    Pool.Transfer.Caller.andi (Check.shiftedLevel l position &&& 511) (by rfl),
    PadIntegral.branch (dest := writePC) jump (by decide +kernel) (by exact take) (by kernel_rfl)]
  cases jump <;> rfl

theorem probeRunAt {jump : Bool} (cur : s.regs.get 10 = base) (level : s.regs.get 15 = l.tag)
    (held : s.regs.get 13 = g.tag) (f : s.regs.get 12 = l.factor)
    (val : s.regs.get 11 = advanceAt start l) (take : bcond .BNE (index l start) 0 = jump) :
    Early.run loopPC s probe imageBank =
      some (if jump then writePC else popPC,probed s base start l g) := by
  rw [show probe = setup ++ test by kernel_rfl]
  exact Early.run_chain (setupRun cur level held f)
    (testRun (s := configured s base l g) (l := l) val rfl take)

theorem probeRun (cur : s.regs.get 10 = base) (level : s.regs.get 15 = l.tag)
    (held : s.regs.get 13 = g.tag) (f : s.regs.get 12 = l.factor)
    (val : s.regs.get 11 = advanceAt start l) (ne : index l start ≠ 0) :
    Early.run loopPC s probe imageBank = some (writePC,probed s base start l g) :=
  probeRunAt (jump := true) cur level held f val (by simpa [bcond] using ne)

theorem finish (h : Ready s base sp start l g) :
    ∃ t, Early.run alignPC (shifted s sp start l g) ((align ++ probe) ++ write) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post s t base sp start l := by
  have edit := edits s sp
  obtain ⟨t,path,out⟩ := Return.run (probed (aligned s sp start l g) base start l g)
    base (advanceAt start l) sp (s.regs.get 1) h.cursor rfl rfl ⟨h.ok,same h.free _⟩ h.value.1
    (edit.has ⟨_,h.value.2⟩) (.inr h.below)
  have test := probeRun (s := aligned s sp start l g) (l := l) (g := g) (base := base)
    (start := start) h.cursor rfl rfl rfl rfl h.inside
  refine ⟨t,Early.run_chain (Early.run_chain (alignRun s sp start l g h.lower) test) path,
    out.stack,out.ra,out.read,?_,_,edit,out.writes⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₁,h₂,h₅,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇⟩ := hk
  rw [out.keeps k (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨h₁,h₂⟩)]
  simp only [probed,checked,configured,aligned,shifted,prepared,loaded,sized,pushed,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₂,ite_eq_right h₅,ite_eq_right h₁₁,ite_eq_right h₁₂,ite_eq_right h₁₃,
    ite_eq_right h₁₄,ite_eq_right h₁₅,ite_eq_right h₁₆,ite_eq_right h₁₇]

end M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
