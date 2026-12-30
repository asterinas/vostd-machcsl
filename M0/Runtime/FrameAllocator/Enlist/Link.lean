import M0.Runtime.FrameAllocator.Enlist.Proof

/-! Retry the inlined compare-exchange, then perform all stores through
the descriptor page table. The direct map is only used to fetch code. -/
namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2700000

variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem ready (p : Plan b) (out : Insert.Post s t lo k) (f : Slot.Frame b lo)
    (cell : Slot.Cell b s.mem lo) : Ready b t lo k := by
  obtain ⟨_,save,scratch⟩ := out.trace
  exact ⟨f,(cell.keep save (f.below p)).keep scratch (f.below p),out.cursor,
    out.addr,out.unused,out.order⟩

theorem Post.keep {a n x} (out : Post b s t lo k) (p : Plan b)
    (f : Slot.Frame b lo) (old : Report.Word s.mem a n x)
    (below : a.toNat + n ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Report.Word t.mem a n x :=
  out.writes.keep old (.inr (Nat.le_trans below (f.afterDataAt p 0 (by decide))))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu) rows exitPC
      ((done b s lo k).own cpu) := by
  have exec := Insertion.Activate.path cpu hc bank (Tree.access cpu hc b rsw)
    (Slot.dynamic (rsw := rsw) cpu hc p cov ram h.frame) linked (inputs h)
  have list : Insertion.Activate.rows entry globalCode = rows := by kernel_rfl
  have finish : entry + 44 = exitPC := by kernel_rfl
  rw [list,finish] at exec
  exact exec

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k) :
    (contract (GF := GF) cpu b s lo k).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (path (rsw := rsw) cpu hc bank p cov ram h).consequence .rfl
  iintro H
  iexists done b s lo k
  iframe H
  ipureintro
  exact post p h

end M0.Runtime.FrameAllocator.Enlist
