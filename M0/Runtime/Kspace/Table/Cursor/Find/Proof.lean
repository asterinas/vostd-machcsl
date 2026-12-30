import M0.Runtime.Kspace.Table.Cursor.Find.Locate

/-! The narrow path uses the borrowed root itself as the source of
the load. The acquire fence, checks and PPN reconstruction leave
that page unchanged. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open PadIntegral (branch literal)
open Pool.Transfer.Caller (andi)

def loaded (s : State) (root limit : PAddr) (f : Bytes) :=
  (((located s root limit).set 12 (Enter.selected f 256)).set 13 1).set 27 3

private theorem acquire {r : RegMap} {m : Memory} {pc npc : PAddr} {ops : List Instruction} :
    Instruction.execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.fence 0 2 3 0 0)⟩::ops) =
      Instruction.execute bank npc ⟨r,m⟩ ops := by
  rw [Instruction.execute,ite_eq_left rfl]
  rfl

theorem readRun (h : Ready s root limit) (l : Lookup bank root first f) :
    Early.run loadPC (Memset.lend (located s root limit) root 4096 f) read bank =
      some (branchPC,Memset.lend (loaded s root limit f) root 4096 f) := by
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref (Enter.loaded l.mapped (by decide : 256 < 512) s.mem f),
    andi 1 (by exact l.valid),Steps.addi 3 (by change s.regs.get 20 + (-1) = _; rw [h.top]; rfl),
    acquire,branch (dest := branchPC) true (by decide +kernel) rfl (by kernel_rfl)]
  rfl

def checked (s : State) (root limit : PAddr) (f : Bytes) :=
  ((loaded s root limit f).set 13 1).set 11 0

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

theorem checkRun (h : Ready s root limit) (l : Lookup bank root first f) :
    Early.run branchPC (loaded s root limit f) check imageBank =
      some (childPC,checked s root limit f) :=
  checkAt (u := loaded s root limit f) rfl l.nonleaf h.empty

def found (s : State) (root limit first : PAddr) (f : Bytes) :=
  let q := (checked s root limit f).set 12 (Enter.selected f 256 <<< 2)
  (q.set 10 3).set 9 first

private theorem childAt {u : State} {v : PAddr} (pte : u.regs.get 12 = v)
    (tag : u.regs.get 27 = 3) (decoded : (v <<< 2) &&& u.regs.get 23 = first)
    (order : u.regs.get 21 = 3) :
    Early.run childPC u child imageBank =
      some (exitPC,((u.set 12 (v <<< 2)).set 10 3).set 9 first) := by
  apply Instruction.link (ops := rv_ops% child) (by kernel_rfl)
  erw [Segment.shl (v <<< 2) (by change u.regs.get 12 <<< 2 = _; rw [pte]),
    andi 3 (by change u.regs.get 27 &&& 255 = _; rw [tag]; rfl),
    Segment.mask first (by exact decoded),
    branch (dest := exitPC) true (by decide +kernel)
      (by change bcond .BGEU (u.regs.get 21) 3 = _; rw [order]; rfl)
      (by kernel_rfl)]
  rfl

theorem childRun (h : Ready s root limit) (l : Lookup bank root first f) (small : wide limit = false) :
    Early.run childPC (checked s root limit f) child imageBank =
      some (exitPC,found s root limit first f) := by
  have mask : (Enter.selected f 256 <<< 2) &&& s.regs.get 23 = first := by
    rw [h.mask,l.decoded]
  exact childAt (u := checked s root limit f) (v := Enter.selected f 256) rfl rfl mask
    (by change s.regs.get 21 = _; rw [h.order,level,small]; rfl)

theorem stays (h : Ready s root limit) (big : wide limit = true) (first : PAddr) :
    Post s (stayed s) root limit first := by
  refine ⟨?_,?_,rfl⟩
  · rw [chosen,big]; exact h.table
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [stayed,State.set,RegMap.get,RegMap.set,ite_eq_right hk.2.1,ite_eq_right hk.2.2.1]

theorem descends (s : State) (root first : PAddr) (f : Bytes) (small : wide limit = false) :
    Post s (found s root limit first f) root limit first := by
  refine ⟨by rw [chosen,small]; rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,g,i⟩ := hk
  simp only [found,checked,loaded,located,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right g,ite_eq_right i]

end M0.Runtime.Kspace.Table.Cursor.Find
