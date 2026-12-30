import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Push

/-! Read the depth from the live descriptor through the active
translation tree. The nonleaf depth both rules out an immediate
return and certifies the shift that computes the size of a leaf. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

open PadIntegral (move literal branch core)

def ranked (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  (loaded s d a r).set 10 r.depth.tag

def tested (s : State) (r : Slice) :=
  let t := (s.set 12 1).set 9 r.high
  let t := (t.set 12 (r.depth.tag <<< 3)).set 10 r.depth.factor
  let t := (t.set 12 r.depth.arg).set 10 r.depth.count
  (t.set 13 52).set 13 4096

def shifted (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  (tested (ranked s d a r) r).set 20 r.depth.word

theorem testRun (level : s.regs.get 10 = r.depth.tag) (high : s.regs.get 13 = r.high) :
    Early.run testPC s test imageBank = some (shiftPC,tested s r) := by
  have nonleaf : bcond .BEQ (s.regs.get 10) 1 = false := by rw [level]; exact r.depth.allowed.1
  have shift : s.regs.get 10 <<< (3 : Nat) = r.depth.tag <<< (3 : Nat) := by rw [level]
  have sum : s.regs.get 10 + (r.depth.tag <<< 3) = r.depth.factor := by
    rw [level,BitVec.add_comm]
    rfl
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [literal 1,branch (dest := finishPC) false (by decide +kernel)
      (by exact nonleaf) (by kernel_rfl),move r.high (by exact high),
    Segment.shl (r.depth.tag <<< 3) (by exact shift),Segment.add r.depth.factor (by exact sum),
    Steps.addi r.depth.arg,Pool.Transfer.Caller.andi r.depth.count (by rfl),literal 52,
    branch (dest := panicPC) false (by decide +kernel) (by exact r.depth.allowed.2) (by kernel_rfl),
    core 13 4096]
  rfl

theorem inspectPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram) (h : Ready b s a d r) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC (s.own cpu)
      prefixRows offsetPC ((shifted s d a r).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (beforeRun h)
  have read := AllocEntry.loadLevel (rsw := rsw) (s := loaded s d a r) cpu hc p cov ram h.frame
    levelPC levelRow 10 10 h.node (levelAfter h p)
  have check := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (testRun (s := ranked s d a r) (r := r) rfl h.high)
  have scale := Buddy.shiftAt cpu hc access shiftPC 20 13 12 shift
    (s := tested (ranked s d a r) r) (v := r.depth.word) r.depth.stride
  exact (start.append read).append (check.append scale)

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
