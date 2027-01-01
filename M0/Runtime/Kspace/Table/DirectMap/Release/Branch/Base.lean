import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Effect

/-! At level one the descriptor test goes straight to the release
fence. No page bytes or leaf assumptions are required at this depth. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

namespace Base

def leafTest := rv_sites% snapshot [Enter.testPC,rv_pc% KA.unlockCursor [19]]
def prefixRows := (code Enter.before ++ [(Enter.levelPC,Enter.levelRow)]) ++ code leafTest

theorem included : prefixRows ++ tail ⊆ Release.rows := by
  have split : code Enter.test = code leafTest ++
      code (rv_sites% snapshot [rv_pc% KA.unlockCursor [19],Enter.shiftPC]) := by kernel_rfl
  intro row hit
  simp only [Release.rows,← Enter.rowsEq,Enter.prefixRows,split,prefixRows,List.mem_append] at hit ⊢
  grind only

structure Input (b : BootConfig) (s : State) (a : PAddr) (d : Nat) : Prop where
  room : Enter.Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  frame : Slot.Frame b a
  node : s.regs.get 10 = Slot.va a 0
  level : Report.Word s.mem (Slot.pa b a 0 + 3) 1 1
  flag : Has s.mem (Unlock.flag b a) 1

def loaded (s : State) (d : Nat) (a : PAddr) :=
  ((Enter.pushed s d).set 18 (s.regs.get 12)).set 8 (Slot.va a 0)

theorem before (h : Input b s a d) :
    Early.run entryPC s Enter.before imageBank = some (Enter.levelPC,loaded s d a) := by
  refine Early.run_chain (Enter.pushAt h.room h.stack h.space) ?_
  apply Instruction.link (ops := rv_ops% Enter.save) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 12) (by rfl),PadIntegral.move (Slot.va a 0) (by exact h.node)]
  rfl

theorem toFence (s : State) :
    Early.run Enter.testPC (s.set 10 1) leafTest imageBank =
      some (finishPC,(s.set 10 1).set 12 1) := by
  apply Instruction.link (ops := rv_ops% leafTest) (by kernel_rfl)
  erw [PadIntegral.literal 1,PadIntegral.branch (dest := finishPC) true
    (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem finish (h : Input b s a d) :
    Finish.Ready b s (((loaded s d a).set 10 1).set 12 1) a d := by
  have safe := (h.room.pushEdit s).has h.flag
  have saved : Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs (Enter.pushed s d).mem :=
    Callee.Frame.saved h.space h.room.layout
  refine ⟨⟨h.frame,rfl,safe⟩,h.room.layout,saved,rfl,?_,rfl,rfl⟩
  rw [h.stack,show Enter.bytes.signExtend 64 = BitVec.ofNat 64 112 by decide,
    Enter.sp,Stack.plus,Nat.sub_add_cancel h.room.lower]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Input b s a d) (ok : allow a) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      (s.own cpu) Release.rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Returned b s t a d allow := by
  have access := Tree.access cpu hc b rsw
  have headPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (before h)
  have read := AllocEntry.loadLevel (rsw := rsw) (s := loaded s d a) cpu hc p cov ram
    h.frame Enter.levelPC Enter.levelRow 10 10 h.node (Enter.levelPush h.room h.frame h.level p)
  have test := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (toFence (loaded s d a))
  obtain ⟨t,path,out⟩ := Finish.run (rsw := rsw) cpu hc image p cov ram (finish h)
  exact ⟨t,Replay.Program.embedTransition (((headPath.append read).append test).append path)
    (fun _ hit => included hit),out.toRestored,out.unlocked,
    .seq (.push (h.room.pushEdit s) (Nat.le_of_eq h.room.beginAt))
      (.unlock h.frame out.writes out.unlocked ok)⟩

end Base
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
