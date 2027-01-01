import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Child
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Back

/-! One reverse iteration keeps the parent block intact.
When the PTE is a pointer, the instructions return to the shared decrement. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

theorem bodyIncluded : code body ⊆ Branch.program :=
  fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem step (h : Ready b s a d r allow f)
    (cur : Loop b s t a d r allow f (i+1)) (lo : r.first ≤ i) (hi : i < r.stop) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg startPC
      iprop(t.own cpu ∗ block a 4096 f) Branch.program (if r.first = i then finishPC else startPC)
      iprop(u.own cpu ∗ block a 4096 f) ∧ Loop b s u a d r allow f i := by
  have access := Tree.access cpu hc b rsw
  have args := (cur.point (Nat.lt_succ_of_le lo)).args
  have index := Nat.lt_of_lt_of_le hi (Slice.indices h.valid).2
  rcases h.slots i lo hi with leaf | ⟨child,ok,slot,fits,frame,level,flag⟩
  · have trace := Scan.step h.region args lo index leaf
    have path := Table.Enter.lendPath cpu hc access ram trace
    exact ⟨_,Replay.Program.embedTransition path bodyIncluded,
      cur.advance p h.room lo (Checked.ofLeaf t leaf)⟩
  obtain ⟨u,down,sent⟩ := Branch.run (rsw := rsw) cpu hc image p cov ram
    (cur.branch h p lo hi slot fits)
  obtain ⟨v,childPath,ret⟩ := Base.run (rsw := rsw) cpu hc image p cov ram
    (cur.base h p sent frame level flag) ok
  have checked := Checked.ofReturn sent ret ok slot frame
  have back : jumpPc (u.regs.get 1) = stepPC := by rw [sent.ra]; decide +kernel
  rw [back] at childPath
  have trace := Scan.resume imageBank (checked.args args) lo index
  have up := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ trace
  have path := (down.append (childPath.frame _)).append (up.frame _)
  refine ⟨_,Replay.Program.embedTransition path ?_,cur.advance p h.room lo checked⟩
  intro row hit
  rcases List.mem_append.mp hit with left | tail
  · rcases List.mem_append.mp left with first | childStep
    · exact Branch.included first
    exact List.mem_append_left _ childStep
  exact bodyIncluded (Branch.further tail)

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
