import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Proof
import M0.Runtime.Transport.Bank

/-! Link the normalizer's capacity guard and single-row append to MachCSL.
The successful path starts with the search result in registers and ends
at the next search or the start of compaction. -/
namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def fullPC := rv_next% base [319]

/-- The full-table branch transfers to the error entry without writing
either array. No assertion about the handler itself is needed. -/
theorem full {s : Early.State} (limit : s.regs.get 17 = 511) (n : 512 ≤ (s.regs.get 11).toNat)
    (bank : RamBank) : Early.run emit s Merge.normalizeRegions_at246 bank = some (fullPC,s) := by
  have h : obligationsIn bank (fun _ => true) fullPC (fun t => t = s) emit s Merge.normalizeRegions_at246 =
      (bcond .BLTU (s.regs.get 17) (s.regs.get 11) = true ∧ s = s) := by kernel_rfl
  have cmp : bcond .BLTU (s.regs.get 17) (s.regs.get 11) = true := by
    rw [limit,bcond,BitVec.ult_iff_toNat_lt]
    exact n
  obtain ⟨_,run,rfl⟩ := soundIn (Eq.mpr h ⟨cmp,rfl⟩)
  exact run

def EmitSlot.row (p : EmitSlot) (x z : Addr) : Region := ⟨x,z-x,Store.value .sb p.tag⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def emitContract (cpu : CPU) (k : Nat) (p : EmitSlot) (s : Early.State) (xs dst : Bytes)
    (prior : List Region) (x z h : Addr) : Binary.Contract GF where
  entry := emit
  exitPC := after p
  code := Early.code push
  pre := s.own cpu
  post := iprop% ∃ t : Early.State,
    ⌜stageFor k (Merge.work (deposit p xs x (z-x)) dst) (word (p.index+1)) z h t ∧
      t.regs.get 28 = word p.index ∧ t.regs.get 3 = s.regs.get 3 ∧
      encodes (deposit p xs x (z-x)) (prior ++ [p.row x z])⌝ ∗ t.own cpu

theorem emitValid [BootWindow] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    {k : Nat} {p : EmitSlot} {s : Early.State} {xs dst : Bytes} {prior : List Region} {x z h : Addr}
    (mem : View.backed machine.ram s.mem)
    (hs : preparedFor k (Merge.work xs dst) (word p.index) x h z p.tag s)
    (enc : encodes xs prior) (len : prior.length = p.index)
    (branch : bcond .BLTU z h = p.more) :
    (emitContract (GF := GF) cpu k p s xs dst prior x z h).Valid phys (T cpu) cpu cfg := by
  have count := enc.1
  rw [len] at count
  obtain ⟨t,run,stage,prev⟩ := emitSlot p xs dst hs count branch
  have gp := Early.run_preserves (k := 3) (by decide +kernel) run
  have table := encodes_append enc (len.symm ▸ p.within) (p.row x z)
  rw [len] at table
  have dy := Early.run_pathIn (bank := machine.ram) ⟨Nat.le_refl _,Nat.le_refl _⟩
    cpu cfg hc _ _ _ _ _ (View.sites_bank mem run)
  unfold Binary.Contract.Valid
  dsimp only [emitContract]
  apply Binary.path.consequence dy
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨stage,prev,gp,table⟩

end M0.Runtime.Geometry.Normalize
