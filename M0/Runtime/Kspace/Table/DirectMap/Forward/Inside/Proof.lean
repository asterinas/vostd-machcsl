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

variable {s t : State} {base sp start : PAddr} {l : Page} {g : Depth}

def probed (s : State) (base start : PAddr) (l : Page) (g : Depth) :=
  let t := (s.set 12 (l.factor + 3)).set 16 (l.tag <<< 4)
  let t := (t.set 14 (0 - g.tag)).set 16 ((l.tag <<< 4) + base)
  let t := (t.set 15 (l.tag + 1)).set 16 ((l.tag <<< 4) + base + (-16))
  let t := (t.set 17 3).set 5 1
  let t := t.set 13 (Check.shiftedLevel l (advanceAt start l))
  t.set 13 (index l start)

theorem probeRun (cur : s.regs.get 10 = base) (level : s.regs.get 15 = l.tag)
    (held : s.regs.get 13 = g.tag) (f : s.regs.get 12 = l.factor)
    (val : s.regs.get 11 = advanceAt start l) (ne : index l start ≠ 0) :
    Early.run loopPC s probe imageBank = some (writePC,probed s base start l g) := by
  have take : bcond .BNE (index l start) 0 = true := by simpa [bcond] using ne
  have add : (l.tag <<< 4) + s.regs.get 10 = (l.tag <<< 4) + base := by rw [cur]
  apply Instruction.link (ops := rv_ops% probe) (by kernel_rfl)
  erw [Steps.addi (l.factor + 3) (by exact congrArg (· + 3) f),
    Segment.shl (l.tag <<< 4) (by exact congrArg (fun x : PAddr => x <<< 4) level),
    Steps.sub (0 - g.tag) (by exact congrArg (0 - ·) held),
    Segment.add ((l.tag <<< 4) + base) (by exact add),Steps.addi (l.tag + 1) (by exact congrArg (· + 1) level),
    Steps.addi ((l.tag <<< 4) + base + (-16)),PadIntegral.literal 3,PadIntegral.literal 1,
    Steps.alu (Check.shiftedLevel l (advanceAt start l)) (by
      exact congrArg (fun x : PAddr => Check.shiftedLevel l x) val),
    Pool.Transfer.Caller.andi (index l start) (by rfl),
    PadIntegral.branch (dest := writePC) true (by decide +kernel) (by exact take) (by kernel_rfl)]
  rfl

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
  simp only [probed,aligned,shifted,prepared,loaded,sized,pushed,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₂,ite_eq_right h₅,ite_eq_right h₁₁,ite_eq_right h₁₂,ite_eq_right h₁₃,
    ite_eq_right h₁₄,ite_eq_right h₁₅,ite_eq_right h₁₆,ite_eq_right h₁₇]

end M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
