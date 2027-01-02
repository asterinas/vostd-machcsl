import M0.Runtime.Kspace.Table.Boot.Proof
import M0.Runtime.Kspace.Table.Boot.Windows
import M0.Runtime.WordCopy.Windows

/-! Share the checked memset and preemption guard windows with
descriptor construction. Only the new callers and callees extend
the linked instruction footprint. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Format Iris.BI Iris.ProofMode

theorem guardSites : Borrow.Guard.rows ++ Encode.rows ++ Borrow.Guard.releaseRows ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i h
  simp only [Console.reservedCode,Console.borrowCode,Console.borrowEntry,
    Writeback.allRows,Traversal.throughConversion,Borrow.Leave.rows,List.mem_append] at h ⊢
  grind only

theorem windows : rows ⊆ Console.program.rows := by
  have zero : Memset.rows ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    exact fun _ hi => List.mem_append_left _ (Console.fillRows hi)
  refine List.Subset.trans (l₂ := (Console.tableCode ++ WordCopy.rows) ++
      (Memset.rows ++ ((Borrow.Guard.rows ++ Encode.rows ++ Borrow.Guard.releaseRows) ++
        (Cache.Request.rows ++ Replenish.boundaryRows)))) ?_
    (List.append_subset.mpr ⟨List.append_subset.mpr ⟨Refill.tableRows,WordCopy.windows⟩,List.append_subset.mpr
      ⟨zero,List.append_subset.mpr ⟨guardSites,List.append_subset.mpr ⟨requestWindows,responseWindows⟩⟩⟩⟩)
  intro i hi
  simp only [rows,afterClaim,protectedRows,reloadRows,seriesRows,followRows,directRows,
    Cursor.Dfs.Root.rows,Cursor.Dfs.Descend.rows,Cursor.Dfs.Descend.extra,Cursor.Approach.finishRows,
    Cursor.New.publishRows,
    DirectMap.allRows,DirectMap.Initial.rows,
    Cursor.Approach.lockRows,Cursor.Approach.rows,Cursor.rows,Cursor.extra,Cursor.Lock.rows,Cursor.Lock.extra,remainingRows,Replenish.Cycle.runRows,
    Replenish.Cycle.issueRows,Replenish.Cycle.partialRows,Cached.resumeRows,Cached.finalRows,Leave.rows,Leave.extra,
    Replenish.boundaryRows,Cached.code,Loop.requestRows,Advance.allRows,
    Console.tableCode,Clear.rows,Guard.rows,Guard.extra,Enter.rows,AllocEntry.rows,
    AllocEntry.Success.rows,AllocEntry.Success.prefixRows,AllocEntry.Success.suffixRows,
    AllocEntry.Claimed.rows,AllocEntry.Zero.rows,AllocEntry.Zero.prefixRows,AllocEntry.Zero.lockRows,
    AllocEntry.EncodeChild.rows,List.mem_append] at hi ⊢
  grind only

def active (b : BootConfig) :=
  Input.mappedAll b ∧ ¬ Refill.recursive b ∧ Refill.granted b

instance (b : BootConfig) : Decidable (active b) := by unfold active; infer_instance

theorem entry (yes : active b) : Refill.target b = Claim.entry := by
  simp only [Refill.target,ite_eq_right yes.2.1,Dispatch.exitPC,Refill.success,
    decide_eq_true_eq,ite_eq_left yes.2.2]
  rfl

def Outcome (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) :=
  if active b then ∃ x, Client b s (Refill.block b) Next.tableSP x ∧
    Result img b s t r (Refill.block b) x
  else t = s

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem complete (yes : active b) (elf : Kspace.ImageOK img)
    (history : Input.allocatorPost img b s u r tree) (seed : KernelFields.Seed s)
    (prev : Refill.Complete img b u t)
    (real : BootImage) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Claim.entry
      iprop(t.own cpu ∗ real.pool r.free) rows (exitPC b (Refill.block b))
      iprop(∃ z : State, ⌜Outcome img b t z r⌝ ∗ z.own cpu ∗ resources b real r (Refill.block b)) := by
  obtain ⟨supply,ro,x,ready⟩ := client p yes.1 yes.2.1 yes.2.2 history prev
  have page := Clear.selected (k := 3) p supply cov (by decide) yes.2.2
  have src := Refill.source p yes.1 history
  obtain ⟨mask,_,isa⟩ := allocatorISA p yes.1 history seed
  apply (run (rsw := rsw) (real := real) cpu hc image p cov ram elf yes.2.1 yes.2.2
    src prev (captureSegment p yes.1 yes.2.1 history prev) rfl ready ro ⟨mask,refillISA src prev yes.2.1 isa⟩ supply page).consequence .rfl
  iintro ⟨%z,%result,Hz⟩
  iexists z
  iframe Hz
  ipureintro
  rw [Outcome,ite_eq_left yes]
  exact ⟨x,ready,result⟩

end M0.Runtime.Kspace.Table.Boot
