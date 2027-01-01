import M0.Runtime.Kspace.Table.Cursor.New.Pack.Clear
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Payload

/-! Install the retained descriptor and prepare all nine register
arguments for the final cursor write-back. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a source hi : PAddr} {g : Guard} {d : Nat} {m m' : Memory}

variable {w x y z : PAddr}

def written (s : State) (d : Nat) (a : PAddr) (g : Guard) : State :=
  ⟨s.regs.set 11 1,install s.mem (pair d a g)⟩

def loaded (s : State) (d : Nat) (g : Guard) (w x y z : PAddr) : State :=
  let t := ((s.set 10 (g.tag 0)).set 11 w).set 12 (g.tag 1)
  let t := ((t.set 13 x).set 14 (g.tag 2)).set 15 y
  ((t.set 16 (g.tag 3)).set 17 z).set 5 (Stack.addr d + 208)

def finish (s : State) (d : Nat) (a : PAddr) (g : Guard) (w x y z : PAddr) :=
  loaded (written (checked s d g) d a g) d g w x y z

theorem writeRun (layout : Layout d) (space : Walk.StackSpace s.mem)
    (addr : s.regs.get 10 = guardVA d g) (desc : s.regs.get 22 = Slot.va a 0) :
    Early.run setPC s write imageBank = some (loadPC,written s d a g) := by
  have cells := pairReady layout space a g
  obtain ⟨leg,slot⟩ := cells _ List.mem_cons_self
  obtain ⟨leg',slot'⟩ := cells.tail _ List.mem_cons_self
  have base : s.regs.get 10 + 0#64 = guardVA d g := by rw [BitVec.add_zero,addr]
  have off : s.regs.get 10 + 8 = cell d g := by rw [addr,adjacent]
  apply Instruction.link (ops := rv_ops% write) (by kernel_rfl)
  erw [PadIntegral.literal 1,
    Segment.store (op := .sd) leg slot 1 (by exact base),
    Segment.store (op := .sd) leg' slot' (Slot.va a 0) (by exact off) (by exact desc)]
  rfl

theorem loadRun (stack : s.regs.get 2 = sp d)
    (p : Payload s.mem a g d w x y z)
    (out : Read imageBank s.mem (sp d + 8) 8 (Stack.addr d + 208)) :
    Early.run loadPC s load imageBank = some (exitPC,loaded s d g w x y z) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := g.tag 0) (p.tags 0 (by decide))
      (by exact congrArg (· + 64) stack),
    PadIntegral.load (op := .ld) (x := w) (p.first)
      (by exact congrArg (· + 72) stack),
    PadIntegral.load (op := .ld) (x := g.tag 1) (p.tags 1 (by decide))
      (by exact congrArg (· + 80) stack),
    PadIntegral.load (op := .ld) (x := x) (p.second)
      (by exact congrArg (· + 88) stack),
    PadIntegral.load (op := .ld) (x := g.tag 2) (p.tags 2 (by decide))
      (by exact congrArg (· + 96) stack),
    PadIntegral.load (op := .ld) (x := y) (p.third)
      (by exact congrArg (· + 104) stack),
    PadIntegral.load (op := .ld) (x := g.tag 3) (p.tags 3 (by decide))
      (by exact congrArg (· + 112) stack),
    PadIntegral.load (op := .ld) (x := z) (p.fourth)
      (by exact congrArg (· + 120) stack),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 208) (out)
      (by exact congrArg (· + 8) stack)]
  rfl

theorem post (h : ReadyAt s a d source hi g) (p : Payload (filled s.mem d a g) a g d w x y z) :
    PostAt s (finish s d a g w x y z) a d source hi g := by
  have edit := edits h.layout s.mem a g
  refine ⟨h.stack,h.level,rfl,locals h.layout h.locals edit,
    fun ok => edit.has (h.space ok),?_,edit,?_,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hk
    simp only [finish,loaded,written,checked,indexed,zeroed,tagged,State.set,RegMap.get,RegMap.set,
      ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,
      ite_eq_right h₅,ite_eq_right h₆,ite_eq_right h₇,ite_eq_right h₈]
  · intro i hi
    have bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases bound with rfl|rfl|rfl|rfl <;> rfl
  have eq := p.descriptor
  rcases g.cases with rfl|rfl|rfl|rfl <;> exact Option.some.inj eq

theorem execute (h : ReadyAt s a d source hi g) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ PostAt s t a d source hi g := by
  obtain ⟨w,x,y,z,p⟩ := payload h.layout h.space a g
  have prior : Walk.StackSpace (checked s d g).mem :=
    fun ok => (clearEdit h.layout s.mem).has (h.space ok)
  have store := writeRun (s := checked s d g) (g := g) h.layout prior rfl h.descriptor
  have remaining := locals h.layout h.locals (edits h.layout s.mem a g)
  have restored := loadRun (s := written (checked s d g) d a g) (d := d)
    (a := a) (g := g) (w := w) (x := x) (y := y) (z := z) h.stack p remaining.output
  exact ⟨_,Early.run_chain (testRun h) (Early.run_chain store restored),post h p⟩

end M0.Runtime.Kspace.Table.Cursor.New.Pack
