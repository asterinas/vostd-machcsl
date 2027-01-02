import Verification.M0.Image
import M0.Runtime.Late.Rcu.Monitor.Resize.Body.Installed
import M0.Runtime.Late.Probe.Initial

/-! Local post-activation continuations for arbitrary live status bytes.
The linked launch in DirectMap specializes the RCU claim to the zero
word carried through kernel page-table construction. -/
namespace M0.FileChecks.Late
open MachCSL M0.Early M0.Mapped M0.Runtime M0.Artifact M0.Runtime.Late.Probe
open M0.Runtime.Allocation Metadata Metadata.Borrow Kspace.Table Boot.KernelStart
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem symbols : image.checkSymbols KA.lateBindings = true := by decide +kernel

theorem monitorSymbols : image.checkSymbols KA.monitorBindings = true := by decide +kernel

theorem resizeSymbols : image.checkSymbols KA.resizeBindings = true := by decide +kernel

theorem resizeBodyCode :
    Binary.codeOK phys image Runtime.Late.Rcu.Monitor.Resize.Body.rows = true := by
  decide +kernel

theorem probeCode : Binary.codeOK phys image allRows = true := by decide +kernel

theorem slowCode : Binary.codeOK phys image rcuRows = true := by
  rw [rcuRows,Binary.codeOK_append,Bool.and_eq_true]
  have sites := probeCode
  rw [allRows,Binary.codeOK_append,Bool.and_eq_true] at sites
  exact ⟨sites.1,by decide +kernel⟩

theorem coldCode : Binary.codeOK phys image Runtime.Late.Rcu.coldRows = true := by
  rw [Runtime.Late.Rcu.coldRows,Binary.codeOK_append,Bool.and_eq_true]
  exact ⟨slowCode,by decide +kernel⟩

theorem claimCode : Binary.codeOK phys image Runtime.Late.Rcu.claimRows = true := by
  rw [Runtime.Late.Rcu.claimRows,Binary.codeOK_append,Bool.and_eq_true]
  exact ⟨coldCode,by decide +kernel⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {b : BootConfig} {s z : State} {r : FreeRAM}
    {x : BitVec 32} {a word parent : PAddr} {real : BootImage} {rsw : Nat → BitVec 2}
    {cfg : MConf} {v : Status} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (ram : b.ram.Within machine.ram) (h : Returned image b s z r a x word parent)
    (yes : prepared b = true) (small : Cursor.wide b.limit = false)
include hc ram h yes small

def atReturn (cpu : CPU) (b : BootConfig) (real : BootImage) (r : FreeRAM)
    (a word parent : PAddr) (rsw : Nat → BitVec 2) (cfg : MConf) (z : State)
    (xs : Binary.Code) (pc : PAddr) (t : State) (writes : Bool := false) : Prop :=
  let c := finalConfig b a cfg
  let K := Boot.KernelStart.resources (GF := GF) b real r a word parent cpu rsw
  let U := if writes then Boot.KernelStart.writable (GF := GF) b real r a word parent cpu rsw else K
  windows image xs ∗ confCells cpu (.own 1) .Supervisor c ∗ clockCells cpu ∗
    pcIs cpu (resumePC b) ∗ K ∗ z.own cpu ∗ Binary.resumeAt U cpu c pc (t.own cpu) ⊢ wpLoop cpu

theorem checks (flags : Flags z v) :
    atReturn (GF := GF) cpu b real r a word parent rsw cfg z allRows (stop v) (result z v) :=
  afterActivation (real := real) (rsw := rsw) cpu hc ram h yes small flags image probeCode

theorem coldRcu {w : BitVec 32} (flagWord : Report.Word z.mem (phys rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    atReturn (GF := GF) cpu b real r a word parent rsw cfg z rcuRows KA.rcuSlow (entered z 0) :=
  toRcu (real := real) (rsw := rsw) cpu hc ram h yes small flagWord cold image slowCode

theorem coldClaim {w : BitVec 32} (flagWord : Report.Word z.mem (phys rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    atReturn (GF := GF) cpu b real r a word parent rsw cfg z Runtime.Late.Rcu.claimRows
      Runtime.Late.Rcu.Claim.exitPC (Runtime.Late.Rcu.afterClaim z w) true :=
  Runtime.Late.Rcu.afterActivation (real := real) (rsw := rsw) cpu hc ram h yes small flagWord cold image claimCode

end M0.FileChecks.Late
