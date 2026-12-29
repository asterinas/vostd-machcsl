import M0.Memory.Regions.DramInput
import MachCSL.URunRW

/-! The reservation iterator discriminant is loaded with seven adjacent
bytes. Only bit zero is observed. Keep the other bytes arbitrary. -/
namespace M0.Regions.Dram
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

def tagPC := rv_pc% KA.parse_memory_regions [148]
def tagNext := rv_pc% KA.parse_memory_regions [149]
def mid (s : State) := finish Search.iteratorPC s (program.take 199)
def prior (s : State) := finish Search.iteratorPC s (program.take 194)
theorem masked (xs : Bytes) (off : Nat) (hz : xs off = 0) : read xs off 8 &&& 1 = 0 := by
  have ht := nth_read xs off 8 0 (by decide)
  simp only [Nat.add_zero, hz] at ht
  have hbit := congrArg (fun v : BitVec 8 => v.getLsbD 0) ht
  simp [nthByte] at hbit
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : i = 0
  · subst i
    simpa using hbit
  simp [he]

private theorem tag_one (s : State) (h : s.regs.get 10 &&& 1 = 0)
    (i : Site) (hp : tagPC = i.pc) (he : i.act = .core (.andi 10 10 1))
    (hn : i.row.npc i.pc = tagNext) :
    Early.run tagPC s [i] = some (tagNext, s.set 10 0) := by
  rw [Early.run, ite_eq_left hp, he, hn]
  simp only [Act.run, Action.compute, checkedWrite, applyWord_eq,
    show BitVec.signExtend 64 (1 : BitVec 12) = 1 by decide, h]
  rfl

theorem tag_step (s : State) (h : s.regs.get 10 &&& 1 = 0) :
    Early.run tagPC s ((program.drop 199).take 1) = some (tagNext, s.set 10 0) := by
  have he : (program.drop 199).take 1 = [Sites.parse_memory_regions_at148[0]'(by decide)] := by kernel_rfl
  rw [he]
  exact tag_one s h _ rfl rfl rfl

variable (r : RegMap) (lo dst gap src ro dt : Bytes)

theorem before_tag :
    let s := start r lo dst gap src ro dt
    Early.run Search.iteratorPC s (program.take 199) = some (tagPC, mid s) := by
  dsimp only
  kernel_rfl

def tagSpan (s : State) := s.mem[2]?.getD ⟨0, 0, fun _ => 0⟩

theorem tag_value :
    let s := start r lo dst gap src ro dt
    let t := prior s
    (mid s).regs.get 10 = (tagSpan t).read
      (physical (effective t.regs 22 0x30)) 8 := by
  dsimp only
  kernel_rfl

theorem tag_byte :
    let t := prior (start r lo dst gap src ro dt)
    (tagSpan t).bytes ((tagSpan t).offset (physical (effective t.regs 22 0x30))) = 0 := by
  dsimp only
  kernel_rfl

theorem through_tag :
    let s := start r lo dst gap src ro dt
    Early.run Search.iteratorPC s program =
      Early.run tagNext ((mid s).set 10 0) (program.drop 200) := by
  dsimp only
  have eq : program = program.take 199 ++ ((program.drop 199).take 1 ++ program.drop 200) := by
    rw [show program.drop 200 = (program.drop 199).drop 1 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [eq]
  have hb := before_tag r lo dst gap src ro dt
  have hv := tag_value r lo dst gap src ro dt
  dsimp only [Span.read] at hb hv
  have hh := tag_step (mid (start r lo dst gap src ro dt)) (by
    rw [hv]
    exact masked _ _ (tag_byte r lo dst gap src ro dt))
  rw [run_append, hb, Option.bind_some, run_append, hh, Option.bind_some]

end M0.Regions.Dram
