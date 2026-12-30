import M0.Runtime.Kspace.Table.Enter.Lookup
import M0.Runtime.Kspace.Table.AllocEntry.Code

/-! Publish one PTE through the current linear map. The new table is
not yet active: the mapping token belongs to the early page tables,
and the constructor still owns all bytes of this root as ordinary RAM. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open AllocEntry (storePC againPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s : State} {bank : RamBank} {a v : PAddr} {i : Nat}

private def storePte := rv_sites% KA.tableAllocEntrySnapshot [storePC,againPC]

theorem storeRun (region : Memset.Region bank a 4096) (hi : i < 512)
    (addr : s.regs.get 11 = direct (wordAt a i)) (value : s.regs.get 10 = v) (f : Bytes) :
    Early.run storePC (Memset.lend s a 4096 f) storePte bank =
      some (againPC,Memset.lend s a 4096 (write f (8 * i) 8 v)) := by
  have load := loaded region hi s.mem f
  have target : s.regs.get 11 + 0#64 = wordAt (direct a) i := by
    rw [BitVec.add_zero,addr,wordAt,direct_add]; rfl
  apply Instruction.link (ops := rv_ops% storePte) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.store (op := .sd) load.1 ⟨_,load.2⟩ v (by exact target) (by exact value)]
  rw [(region.legal hi).1]
  simp only [Store.width,put,region.cover f hi,ite_true,Span.set,Span.offset,region.cell (Nat.le_of_lt hi),
    Nat.add_sub_cancel_left]
  rfl

theorem storePath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (covered : bank.Within machine.ram)
    (region : Memset.Region bank a 4096) (hi : i < 512)
    (addr : s.regs.get 11 = direct (wordAt a i)) (value : s.regs.get 10 = v) (f : Bytes) :
    Binary.path phys K cpu cfg storePC iprop(s.own cpu ∗ block a 4096 f)
      [(storePC,AllocEntry.store)] againPC iprop(s.own cpu ∗ block a 4096 (write f (8 * i) 8 v)) :=
  lendPath cpu hc access covered (storeRun region hi addr value f)

end M0.Runtime.Kspace.Table.Enter
