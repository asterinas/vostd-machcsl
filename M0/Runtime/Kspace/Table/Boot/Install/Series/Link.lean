import M0.Runtime.Kspace.Table.Boot.Install.Series.Proof

/-! A nonempty sequence enters at the already selected level.
The emitted loop is reused for any further entries. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (ok : Valid q) (pre : Prepared b q s 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(s.own cpu ∗ block q.node 4096 (fun _ => 0)) (rowsAt q.mapper) (q.pc q.steps)
      iprop(∃ t : State, ⌜Result b q s t q.steps⌝ ∗
        t.own cpu ∗ block q.node 4096 (q.table q.steps)) := by
  have first := one (rsw := rsw) cpu hc image p cov ram ok pre ok.span.nonempty
  have all := first.bind
    (own := fun u : State => iprop(u.own cpu ∗ block q.node 4096 (q.table 1)))
    (fun _ out => repeatFrom cpu hc image p cov ram ok pre out (by decide) ok.span.nonempty)
  exact Replay.Program.embedTransition all fun _ hit =>
    (List.mem_append.mp hit).elim (fun x => List.mem_append_right _ x) id

theorem valid (ok : Valid q) (pre : Prepared b q s 0) :
    (contract (GF := GF) cpu b q s).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram ok pre

end M0.Runtime.Kspace.Table.Boot.Install.Series
