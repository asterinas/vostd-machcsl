import M0.Runtime.Kspace.Table.Cursor.Find.Locate

/-! The narrow path uses the borrowed root itself as the source of
the load. The acquire fence, checks and PPN reconstruction leave
that page unchanged. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open PadIntegral (branch literal)
open Pool.Transfer.Caller (andi)

variable {i : Nat} {stop : Bool}

def loaded (s : State) (root : PAddr) (i : Nat) (f : Bytes) :=
  (((located s root i).set 12 (Enter.selected f i)).set 13 1).set 27 3

private theorem acquire {r : RegMap} {m : Memory} {pc npc : PAddr} {ops : List Instruction} :
    Instruction.execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.fence 0 2 3 0 0)⟩::ops) =
      Instruction.execute bank npc ⟨r,m⟩ ops := by
  rw [Instruction.execute,ite_eq_left rfl]
  rfl

theorem readRun (h : Shared s root i stop) (l : Lookup bank root first f i) :
    Early.run loadPC (Memset.lend (located s root i) root 4096 f) read bank =
      some (branchPC,Memset.lend (loaded s root i f) root 4096 f) := by
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref (Enter.loaded l.mapped h.bound s.mem f),
    andi 1 (by exact l.valid),Steps.addi 3 (by change s.regs.get 20 + (-1) = _; rw [h.top]; rfl),
    acquire,branch (dest := branchPC) true (by decide +kernel) rfl (by kernel_rfl)]
  rfl

def checked (s : State) (root : PAddr) (i : Nat) (f : Bytes) :=
  ((loaded s root i f).set 13 1).set 11 0

private theorem checkAt {u : State} (top : u.regs.get 11 = 4)
    (nonleaf : u.regs.get 12 &&& 14 = 0) (empty : u.regs.get 10 = 0) :
    Early.run branchPC u check imageBank = some (childPC,(u.set 13 1).set 11 0) := by
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [literal 1,branch (dest := rootPC) false (by decide +kernel)
      (by change bcond .BEQ (u.regs.get 11) 1 = _; rw [top]; rfl) (by kernel_rfl),
    andi 0 (by exact nonleaf),branch (dest := rootPC) false (by decide +kernel) (by kernel_rfl)
      (by kernel_rfl),
    branch (dest := childPC) true (by decide +kernel)
      (by change bcond .BEQ (u.regs.get 10) 0 = _; rw [empty]; rfl) (by kernel_rfl)]
  rfl

theorem checkRun (h : Shared s root i stop) (l : Lookup bank root first f i) :
    Early.run branchPC (loaded s root i f) check imageBank =
      some (childPC,checked s root i f) :=
  checkAt (u := loaded s root i f) rfl l.nonleaf h.empty

def nextPC (stop : Bool) := if stop then exitPC else rv_pc% KA.cursorNew [154]

def found (s : State) (root first : PAddr) (i : Nat) (f : Bytes) :=
  let q := (checked s root i f).set 12 (Enter.selected f i <<< 2)
  (q.set 10 3).set 9 first

private theorem childAt {u : State} {v : PAddr} (pte : u.regs.get 12 = v)
    (tag : u.regs.get 27 = 3) (decoded : (v <<< 2) &&& u.regs.get 23 = first)
    (lock : bcond .BGEU (u.regs.get 21) 3 = stop) :
    Early.run childPC u child imageBank =
      some (nextPC stop,((u.set 12 (v <<< 2)).set 10 3).set 9 first) := by
  apply Instruction.link (ops := rv_ops% child) (by kernel_rfl)
  erw [Segment.shl (v <<< 2) (by change u.regs.get 12 <<< 2 = _; rw [pte]),
    andi 3 (by change u.regs.get 27 &&& 255 = _; rw [tag]; rfl),
    Segment.mask first (by exact decoded),
    branch (dest := exitPC) stop (by decide +kernel) (by exact lock) (by kernel_rfl)]
  rfl

theorem childRun (h : Shared s root i stop) (l : Lookup bank root first f i) :
    Early.run childPC (checked s root i f) child imageBank =
      some (nextPC stop,found s root first i f) := by
  have mask : (Enter.selected f i <<< 2) &&& s.regs.get 23 = first := by
    rw [h.mask,l.decoded]
  exact childAt (u := checked s root i f) (v := Enter.selected f i) rfl rfl mask
    h.lock

theorem stays (h : Ready s root limit) (big : wide limit = true) (first : PAddr) :
    Post s (stayed s) root limit first := by
  refine ⟨?_,?_,rfl⟩
  · rw [chosen,big]; exact h.table
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [stayed,State.set,RegMap.get,RegMap.set,ite_eq_right hk.2.1,ite_eq_right hk.2.2.1]

theorem kept (s : State) (root first : PAddr) (i : Nat) (f : Bytes)
    (k : BitVec 5) (hk : k ∉ [9,10,11,12,13,18,27]) :
    (found s root first i f).regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,g,j⟩ := hk
  simp only [found,checked,loaded,located,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right g,ite_eq_right j]

end M0.Runtime.Kspace.Table.Cursor.Find
