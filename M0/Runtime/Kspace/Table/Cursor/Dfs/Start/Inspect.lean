import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Push

/-! Read the descriptor level using the mapped load rule. The
nonleaf and dynamic shift checks both follow from the level. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}

def ranked (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  (loaded s d a).set 11 r.depth.tag

def adjusted (s : State) (r : Slice) :=
  let t := (s.set 12 1).set 19 (s.regs.get 10)
  let t := (t.set 10 (r.depth.tag <<< 3)).set 10 r.depth.factor
  ((t.set 11 r.depth.arg).set 10 r.depth.count).set 12 52

def tested (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  let t := adjusted (ranked s d a r) r
  ((t.set 8 r.high).set 9 r.low).set 12 4096

def shifted (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  (tested s d a r).set 22 r.depth.word

theorem boundsRun (r : Slice) (h : s.regs.get 11 = r.depth.tag) :
    Early.run testPC s (test ++ bounds) imageBank = some (spanPC,adjusted s r) := by
  have cond : bcond .BEQ (s.regs.get 11) 1 = false := by rw [h]; exact r.depth.allowed.1
  have left : s.regs.get 11 <<< (3 : Nat) = r.depth.tag <<< (3 : Nat) := by rw [h]
  have sum : (r.depth.tag <<< 3) + s.regs.get 11 = r.depth.factor := by rw [h]; rfl
  apply Instruction.link (ops := rv_ops% (test ++ bounds)) (by kernel_rfl)
  erw [literal 1,branch (dest := returnPC) false (by decide +kernel)
      (by exact cond) (by kernel_rfl),move (s.regs.get 10),
    Segment.shl (r.depth.tag <<< 3) (by exact left),Segment.add r.depth.factor (by exact sum),
    Steps.addi r.depth.arg,Pool.Transfer.Caller.andi r.depth.count (by rfl),literal 52,
    branch (dest := panicPC) false (by decide +kernel) (by exact r.depth.allowed.2) (by kernel_rfl)]
  rfl

theorem spanRun (hi : s.regs.get 15 = r.high) (lo : s.regs.get 14 = r.low) :
    Early.run spanPC s span imageBank =
      some (shiftPC,((s.set 8 r.high).set 9 r.low).set 12 4096) := by
  apply Instruction.link (ops := rv_ops% span) (by kernel_rfl)
  erw [move r.high (by exact hi),move r.low (by exact lo),core 12 4096]
  rfl

theorem testRun (h : Ready b s a d r) :
    Early.run testPC (ranked s d a r) inspect imageBank = some (shiftPC,tested s d a r) := by
  refine Early.run_chain (boundsRun (s := ranked s d a r) r rfl) ?_
  exact spanRun (s := adjusted (ranked s d a r) r) (r := r) h.high h.low

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem inspectPath (h : Ready b s a d r) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      prefixRows offsetPC ((shifted s d a r).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (beforeRun h.input)
  have read := AllocEntry.loadLevel (rsw := rsw) (s := loaded s d a) cpu hc p cov ram h.frame
    levelPC levelRow 21 11 rfl (keepLevel h.input p (h.room.pushEdit s))
  have test := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (testRun h)
  have scale := Buddy.shiftAt cpu hc access shiftPC 22 12 11 shift (s := tested s d a r)
    (v := r.depth.word) r.depth.stride
  exact (start.append read).append (test.append scale)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
