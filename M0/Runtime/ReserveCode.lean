import M0.Runtime.Extend

/-! Reserve instruction windows for an Iris continuation after a replayed
prefix. The append operation does not change any transition. -/
namespace M0.Runtime
open MachCSL M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

namespace Replay

private def additional (x : Piece) (code : Switch.Code) : Piece where
  pc := x.pc
  rows := x.rows ++ code
  run := x.run
  sites := x.sites
  agrees := x.agrees
  sound := by
    intro board win hlc GF gs ctx cpu c hc bank within s pf t run
    exact Program.embed (x.sound cpu hc within run) (fun _ mem => List.mem_append_left _ mem)

namespace Program

def reserve (code : Switch.Code) : Program → Program
  | .leaf x => .leaf (additional x code)
  | .fork pivot l r => .fork pivot l (reserve code r)

theorem rows_reserve (p : Program) (code : Switch.Code) :
    (p.reserve code).rows = p.rows ++ code := by
  induction p with
  | leaf => rfl
  | fork pivot l r _ right => rw [reserve,rows,rows,right,List.append_assoc]

theorem step_reserve (p : Program) (code : Switch.Code) (bank : RamBank) (pc : PAddr)
    (s : Early.State) : (p.reserve code).step bank pc s = p.step bank pc s := by
  induction p with
  | leaf x =>
    simp only [step,reserve,lookup,additional]
    split <;> rfl
  | fork pivot l r _ right =>
    rw [reserve,step,lookup,step,lookup]
    split
    · rfl
    exact right

theorem run_reserve (p : Program) (code : Switch.Code) (bank : RamBank) (pc : PAddr)
    (s : Early.State) (n : Nat) : (p.reserve code).run bank pc s n = p.run bank pc s n := by
  induction n generalizing s pc with
  | zero => rfl
  | succ n ih =>
    rw [run,run,step_reserve]
    exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)

end Program
end Replay

theorem ProgramCode.reserve [Board] {img : Image} {p : Replay.Program} {code : Switch.Code}
    (old : ProgramCode img p) (extra : ExtraCode img code) : ProgramCode img (p.reserve code) := by
  obtain ⟨previous,ok,layout,avail,below,covered⟩ := old
  obtain ⟨ok',layout',avail',below',covered'⟩ := extra
  refine ⟨previous,?_,?_,?_,?_,?_⟩
  · rw [Replay.Program.rows_reserve,codeOK_append,ok,ok']
  · simp only [Image.codeLayout,Replay.Program.rows_reserve,pcs,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨layout,layout'⟩
  · simp only [Input.fresh,Replay.Program.rows_reserve,pcs,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨avail,avail'⟩
  · simp only [Replay.Program.rows_reserve,pcs,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨below,below'⟩
  · simp only [Replay.Program.rows_reserve,pcs,List.map_append,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨covered,covered'⟩

end M0.Runtime
