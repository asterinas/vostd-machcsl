import M0.Runtime.Kspace.Table.Cursor.Dfs.Clear.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Inspect
import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Link

/-! In a level-one node the equality at instruction 18 jumps
straight to the DFS epilogue. The parent's saved descriptor and
the entire zero-filled PTE page stay untouched. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat} {l : BitVec 8}

open Start

def leafRows := ((Early.code Start.before ++ [(Start.levelPC,Start.levelRow)]) ++ Early.code Start.test) ++ Early.code Empty.restore

theorem subset : leafRows ⊆ rows := by
  intro row hit
  simp only [leafRows,rows,Start.rows,Start.prefixRows,Start.inspect,Empty.rows,Early.code,List.map_append,
    List.mem_append] at hit ⊢
  grind only

def leafState (s : State) (d : Nat) (a : PAddr) :=
  (Start.loaded s d a).set 11 1

theorem earlyReturn (h : s.regs.get 11 = 1) :
    Early.run Start.testPC s Start.test imageBank = some (Start.returnPC,s.set 12 1) := by
  apply Instruction.link (ops := rv_ops% Start.test) (by kernel_rfl)
  erw [PadIntegral.literal 1,PadIntegral.branch (dest := Start.returnPC) true (by decide +kernel)
    (by change bcond .BEQ (s.regs.get 11) 1 = true; rw [h]; rfl) (by kernel_rfl)]
  rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem leaf (h : InputFrame b s a d 1) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Start.entry (s.own cpu)
      leafRows (Empty.exitPC s) (t.own cpu) ∧ Post s t d := by
  have access := Tree.access cpu hc b rsw
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (beforeRun h)
  have edit := h.room.pushEdit s
  have read := AllocEntry.loadLevel (rsw := rsw) (s := Start.loaded s d a) cpu hc p cov ram h.frame
    Start.levelPC Start.levelRow 21 11 rfl (keepLevel h p edit)
  have short := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (earlyReturn (s := leafState s d a) rfl)
  obtain ⟨t,tail,done⟩ := Empty.finish cpu hc image access h (u := (leafState s d a).set 12 1)
    (Callee.Frame.saved h.space h.room.layout) rfl rfl rfl
  have write : Writes s.mem t.mem (physical (Start.sp d)) 128 := by rw [done.mem]; exact edit
  refine ⟨t,((start.append read).append short).append tail,
    ⟨done.toRestored,fun ok => write.has (h.space ok),?_⟩,write⟩
  intro q n x word sep _
  have := h.room.beginAt
  have := h.room.lower
  exact write.keep word (by unfold apart; omega)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
