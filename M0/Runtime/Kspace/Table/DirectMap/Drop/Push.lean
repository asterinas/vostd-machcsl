import M0.Runtime.Kspace.Table.DirectMap.Drop.Clear

/-! Level one takes the guard immediately. Higher levels range-check
the index and visit each lower tag before joining the same take path. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open PadIntegral (literal branch)

def callPC := rv_pc% KA.initKernelTable [160]

def called (s : State) (d : Nat) :=
  ((s.set 10 (base d)).set 1 (PcRel.upper callPC bodyPC)).set 1 returnPC

theorem callRun (stack : s.regs.get 2 = Stack.addr d) :
    Early.run entry s call imageBank = some (bodyPC,called s d) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [Steps.addi (base d) (by exact congrArg (· + 48) stack),
    PadIntegral.core 1 (PcRel.upper callPC bodyPC)]
  kernel_rfl


variable {g : Pack.Guard} {lo hi : PAddr}

theorem pushRun (h : ReadyAt s d a g lo hi) :
    Early.run bodyPC s push imageBank = some (currentPC,spilled s d) := by
  have slot := (spillSlot h.room h.depth).1
  have ptr : Stack.addr d + (-16) + 8 = saved d := by rw [saved,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% push) (by kernel_rfl)
  erw [PadIntegral.adjust (Stack.addr d + (-16)) (by exact congrArg (· + (-16)) h.stack),
    Segment.store (op := .sd) (va := saved d) slot.1 (h.space slot.2) (s.regs.get 1)
      (by exact ptr) (by kernel_rfl)]
  rfl

def slotIndex (g : Pack.Guard) := BitVec.ofNat 64 g.index

theorem degree (g : Pack.Guard) :
    Load.lbu.extend (g.level.setWidth 8) = g.level ∧
    g.level + (-1) = slotIndex g ∧
    bcond .BEQ (slotIndex g) 0 = decide (g.index = 0) ∧
    bcond .BLTU 4 (slotIndex g) = false ∧
    bcond .BEQ (slotIndex g) 4 = false ∧
    slotIndex g <<< 4 = BitVec.ofNat 64 (16 * g.index) := by
  rcases g.cases with rfl|rfl|rfl|rfl <;> decide +kernel

def selectSites := rv_sites% KA.tableDownSnapshot [currentPC,boundPC]
def boundSites := rv_sites% KA.tableDownSnapshot [boundPC,initPC]
def indexed (s : State) (g : Pack.Guard) :=
  (s.set 11 g.level).set 12 (slotIndex g)

def start (s : State) (d : Nat) (g : Pack.Guard) :=
  let t := (s.set 13 (g.level <<< 4)).set 13 ((g.level <<< 4) + base d)
  (t.set 13 (tag d (g.index - 1))).set 14 (base d + (-16))

theorem selectRun (cursor : s.regs.get 10 = base d)
    (current : Read imageBank s.mem (base d + 105) 1 (g.level.setWidth 8)) :
    Early.run currentPC s selectSites imageBank =
      some ((if decide (g.index = 0) then takePC else boundPC),indexed s g) := by
  obtain ⟨byte,index,test,_⟩ := degree g
  apply Instruction.link (ops := rv_ops% selectSites) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) current (by exact congrArg (· + 105) cursor),byte,
    Steps.addi (slotIndex g) (by exact index),
    branch (dest := takePC) (decide (g.index = 0)) (by decide +kernel) (by exact test) (by kernel_rfl)]
  rfl

theorem boundsRun (level : s.regs.get 12 = slotIndex g) :
    Early.run boundPC s boundSites imageBank = some (initPC,s.set 13 4) := by
  have ok : bcond .BLTU 4 (s.regs.get 12) = false := by
    rw [level]
    exact (degree g).2.2.2.1
  apply Instruction.link (ops := rv_ops% boundSites) (by kernel_rfl)
  erw [literal 4,branch (dest := overflowPC) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

theorem setupRun (cursor : s.regs.get 10 = base d) (level : s.regs.get 11 = g.level)
    (pos : g.index ≠ 0) :
    Early.run initPC s setup imageBank = some (clearPC,start s d g) := by
  have sum : (g.level <<< 4) + s.regs.get 10 = (g.level <<< 4) + base d := by rw [cursor]
  have addr : (g.level <<< 4) + base d + (-32) = tag d (g.index - 1) := by
    rw [BitVec.add_comm _ (base d),BitVec.add_assoc,tag]
    rcases g.cases with rfl|rfl|rfl|rfl
    · exact (pos rfl).elim
    all_goals rfl
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Segment.shl (g.level <<< 4) (by exact congrArg (fun v : PAddr => v <<< (4 : Nat)) level),
    Segment.add ((g.level <<< 4) + base d) (by exact sum),
    Steps.addi (tag d (g.index - 1)) (by exact addr),
    Steps.addi (base d + (-16)) (by exact congrArg (· + (-16)) cursor)]
  rfl

theorem checkRun (level : s.regs.get 12 = slotIndex g) :
    Early.run checkPC s check imageBank = some (takePC,s.set 13 4) := by
  have ok : bcond .BEQ (s.regs.get 12) 4 = false := by
    rw [level]
    exact (degree g).2.2.2.2.1
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [literal 4,branch (dest := invalidPC) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

structure Primed (s t : State) (d : Nat) (g : Pack.Guard) : Prop where
  stack : t.regs.get 2 = Stack.addr d + (-16)
  cursor : t.regs.get 10 = base d
  level : t.regs.get 11 = g.level
  index : t.regs.get 12 = slotIndex g
  mem : t.mem = erase d g.index (spilled s d).mem
  keeps : ∀ k : BitVec 5, k ∉ [1,2,6,10,11,12,13,14,15] → t.regs.get k = s.regs.get k

theorem prepareRun (h : ReadyAt s d a g lo hi) (cursor : s.regs.get 10 = base d) :
    ∃ sites t, Early.run bodyPC s sites imageBank = some (takePC,t) ∧ Primed s t d g ∧
      code sites ⊆ (code before ++ code clear) ++ code check := by
  have first := Early.run_chain (pushRun h)
    (selectRun (s := spilled s d) (g := g) cursor h.afterPush.current)
  have splitBounds : bounds = selectSites ++ boundSites := by kernel_rfl
  by_cases zero : g.index = 0
  · rw [ite_eq_left (by simp [zero])] at first
    refine ⟨_,_,first,⟨rfl,cursor,rfl,rfl,?_,?_⟩,?_⟩
    · rw [zero]; rfl
    · intro k other
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
      obtain ⟨_,b,_,_,f,l,_,_,_⟩ := other
      simp only [indexed,spilled,State.set,RegMap.get,RegMap.set,ite_eq_right b,
        ite_eq_right f,ite_eq_right l]
    intro row hit
    simp only [before,splitBounds,code,List.map_append,List.mem_append] at hit ⊢
    exact .inl (.inl (hit.imp_right (fun h => .inl (.inl h))))
  rw [ite_eq_right (by simp [zero])] at first
  let selected := indexed (spilled s d) g
  let initial := start (selected.set 13 4) d g
  have init := Early.run_chain (boundsRun (s := selected) (g := g) rfl)
    (setupRun (s := selected.set 13 4) (g := g) cursor rfl zero)
  have slots (j : Nat) (hj : j < g.index - 1 + 1) :
      ∃ v, Read imageBank initial.mem (tag d j) 8 v := h.afterPush.lower j (by omega)
  have loop := clearRun (s := initial) (i := g.index - 1) slots rfl rfl
    (by have := g.bound; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g.index)] at loop
  have last := checkRun (s := cleared initial d g.index) (g := g) rfl
  have path := Early.run_chain (Early.run_chain (Early.run_chain first init) loop) last
  refine ⟨_,_,path,⟨rfl,cursor,rfl,rfl,rfl,?_⟩,?_⟩
  · intro k other
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    obtain ⟨_,b,_,_,f,l,i,j,_⟩ := other
    simp only [cleared,initial,start,selected,indexed,spilled,State.set,RegMap.get,RegMap.set,
      ite_eq_right b,ite_eq_right f,ite_eq_right l,ite_eq_right i,ite_eq_right j]
  intro row hit
  rw [show (push ++ selectSites) ++ (boundSites ++ setup) = before by
    simp only [before,splitBounds,List.append_assoc]] at hit
  simp only [code,List.map_append,List.mem_append] at hit ⊢
  exact hit.imp_left (fun h => h.imp_right (fun hit => clearSites _ hit))

end M0.Runtime.Kspace.Table.DirectMap.Drop
