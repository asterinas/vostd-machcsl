import M0.Code.Advance
import M0.DeviceTree.ISA.Feature

/-! The extension loop increments its diagnostic counter only for an
enabled hart. The next iterator call overwrites a1. Check these three
linked blocks for an arbitrary counter and forget just the stored word. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

namespace Counter

def pc := rv_pc% KA.extensionInit [604]
def sp := KernelInit.frameSP
def cursor := sp + 0xc8

def setup (r : Regs) := (r.set 2 (.lit sp)).set 8 (.lit cursor)

def seed (r : Regs) (cs : Cells) (left count : PAddr) : Model :=
  ⟨setup r,⟨0x3d80,1,.lit 0⟩ :: ⟨0x3d40,8,.lit left⟩ :: ⟨0x3ce8,8,.lit count⟩ :: cs⟩

def finish (q : PAddr × Model) := Cut.freeze q.1 { q.2 with cells := q.2.cells.tail }

def resume (img : Image) (dt : File) (r : Regs) (cs : Cells) (left count : PAddr) :=
  (Reloc.run program (data img dt) pc (seed r cs left count) 3).map finish

def bumped (r : Regs) (cs : Cells) (left count : PAddr) : Model :=
  ⟨((setup r).set 10 (.lit 0)).set 11 (.lit (count+1)),
    (Cell.mk 0x3ce8 8 (.lit (count+1))).put (seed r cs left count).cells⟩

theorem step_count (img : Image) (dt : File) (r : Regs) (cs : Cells) (left count : PAddr) :
    Reloc.step program (data img dt) pc (seed r cs left count) =
      some ((rv_pc% KA.extensionInit [63]),bumped r cs left count) := by
  let s := seed r cs left count
  let a := (((setup r).set 10 (.lit 0)).set 10 (.lit 0)).set 11 (.lit count)
  let f := fun v : PAddr => some ((rv_next% pc [4]),a.set 11 (.lit v))
  let tail := fun q : PAddr × Model =>
    Reloc.sites (data img dt) q.1 q.2 (KernelInit.Isa.Sites.extensionInit_at604.drop 4)
  have eq : Reloc.step program (data img dt) pc s =
      ((withWord (count+1) f).map fun q => (q.1,Model.mk q.2 s.cells)).bind tail := by
    dsimp only [s,f,a,tail]
    kernel_rfl
  rw [eq,withWord_eq]
  have set (r : Regs) (i : Reg) (x y : Value) : (r.set i x).set i y = r.set i y := by
    funext j
    simp only [Regs.set]
    split <;> rfl
  simp only [f,a,Option.map_some,Option.bind_some,set]
  rfl

theorem independent (img : Image) (dt : File) (r : Regs) (cs : Cells) (left count : PAddr) :
    resume img dt r cs left count = resume img dt r cs left 0 := by
  unfold resume
  simp only [Reloc.run,step_count,Option.bind_some]
  kernel_rfl


def nextCut (img : Image) (dt : File) (c : Cut) : Option Cut := do
  guard (c.pc == pc && decide (c.model.regs.get 2 = .lit sp) &&
    decide (c.model.regs.get 8 = .lit cursor))
  guard (decide (peek 0x3d80 1 c.cells = some (.lit 0)))
  let some (.lit left) := lookup 0x3d40 8 c.cells | none
  resume img dt c.model.regs c.cells left 0

theorem sameFile (img : Image) (src dt : File) (r : Regs) (cs : Cells) (left : PAddr) :
    resume img dt r cs left 0 = resume img src r cs left 0 := by
  unfold resume
  simp only [Reloc.run,step_count,Option.bind_some]
  kernel_rfl

theorem valid {img : Image} {src : File} (dt : File) {c t : Cut}
    (h : nextCut img src c = some t) : Path (data img dt) c t 3 := by
  unfold nextCut at h
  obtain ⟨_,pre,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,flag,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pre flag
  split at pre <;> try contradiction
  split at flag <;> try contradiction
  rename_i ok byte
  obtain ⟨⟨hp,spEq⟩,s0⟩ := ok
  split at h <;> try contradiction
  rename_i left found
  intro e bank m st acc mem
  let value := read st 0x3ce8 8
  rw [← sameFile _ _ dt,← independent _ _ _ _ _ value] at h
  obtain ⟨⟨q,model⟩,path,rfl⟩ := Option.map_eq_some_iff.mp h
  have start : Match e st (seed c.model.regs c.cells left value).cells := by
    intro x hx
    simp only [seed,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|hx
    · exact mem.peek byte
    · exact mem.lookup found
    · simp only [Cell.agrees,Value.eval,trunc8,value]
    · exact mem _ hx
  have reg : setup c.model.regs = c.model.regs := by
    change c.model.regs 2 = _ at spEq
    change c.model.regs 8 = _ at s0
    funext j
    simp only [setup,Regs.set]
    split
    · subst j; exact s0.symm
    split
    · subst j; exact spEq.symm
    rfl
  obtain ⟨u,run,post,keep⟩ := run_eq acc start path
  refine ⟨u,?_,fun x hx => post _ (List.mem_of_mem_tail hx),keep⟩
  simp only [hp,finish,Cut.thaw]
  simp only [Model.state,seed,reg] at run ⊢
  exact run

end Counter
end M0.Runtime.Reloc.Feature
