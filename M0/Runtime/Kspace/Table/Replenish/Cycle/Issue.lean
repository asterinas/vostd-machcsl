import M0.Runtime.Kspace.Table.Replenish.Cycle
import M0.Runtime.Kspace.Table.Replenish.ISA

/-! A refill supplies the same successful allocation contract as a
cache hit. Reuse the existing install theorem to claim and clear the
first page, write its pointer and increment the parent's child count. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
variable {history : Refill.History} {inv : Cached.Inventory} {y' : View}
    {prev : State} {value : PAddr}

def issueRows := responseRows ++ AllocEntry.Success.rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem issue (elf : Pool.Finish.ImageOK img)
    (real : BootImage) : Step (GF := GF) img b cpu cfg rsw real issueRows := by
  intro regs s root d i x l n f inv y history ex deep _inner _small _hi ok
  obtain ⟨u,iter,reserve,empty,ro,request⟩ := ex.trace
  have input := prepare p (by omega) iter reserve empty ro request
  obtain ⟨v,enter,ready,called⟩ := request.trace
  have start := iter.enter p enter
  have allocation := respond (rsw := rsw) cpu hc image p cov ram input deep ok.1 elf
  rw [responsePC,ok.2.1,called.ret,
    show jumpPc AllocEntry.allocReturn = AllocEntry.allocReturn by decide +kernel] at allocation
  let keep := iprop(block root 4096 f ∗ Cached.assets (GF := GF) real inv)
  refine Binary.path.consequence (P := iprop(s.own cpu ∗ keep)) ?_ ?_ .rfl
  · refine Binary.path.bindFrame (post := fun w => Response img b s w root d inv.count y)
      (own := fun w => w.own cpu) allocation keep ?_
    intro w out
    have receipt := out.delivered p iter.slot iter.room reserve.ledger ex.paid ex.free ok
    have back := receipt.resume p start ready called (by omega)
    have head := receipt.batch.fresh (selected y) List.mem_cons_self
    have last := Cached.install (rsw := rsw) cpu hc image p cov ram back enter.args.ra head
      f inv.used real
    apply last.consequence .rfl
    dsimp only [Cached.assets,Cached.received]
    iintro ⟨%t,%result,Ht,Hrest⟩
    iexists t
    iframe Ht Hrest
    ipureintro
    exact ⟨v,w.mem,start,result.1,receipt.reserve,receipt.pages,receipt.ro,result.2,receipt.batch,
      ex.archive.refill p receipt.preserved.toShape receipt.outside receipt.away receipt.removed,
      ex.cell.imp fun _ cell => out.isa cell⟩
  unfold keep
  iintro ⟨⟨Hs,Hroot⟩,Hrest⟩
  iframe Hs Hroot Hrest

end M0.Runtime.Kspace.Table.Replenish.Cycle
