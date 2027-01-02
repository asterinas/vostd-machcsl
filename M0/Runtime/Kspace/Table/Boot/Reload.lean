import M0.Runtime.Kspace.Table.Boot.Follow

/-! The eighth child request misses in the page cache. Its arguments,
the source of its memory, and the pool to search all come from the
preceding machine execution. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode
variable {real : BootImage} {z : State}

def reloadRows := seriesRows ++ followRows

structure Reloaded (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) : Prop where
  trace : ∃ v, Called img b s v a x ∧ Advanced img b v t r a x

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem reload (elf : Kspace.ImageOK img) (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (fund : Captured.Supply b (Mapping.remaining b) r)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s) (segment : CapturedSegment b s)
    (h : Client b s (Refill.block b) Next.tableSP x) (ro : ReadOnly img s.mem)
    (cell : ∃ mask, DirectMap.PTE.Encode.ISA s.mem mask b.harts)
    (region : Memset.Region b.ram (Refill.block b) 4096) (ok : Writable (Refill.block b))
    (out : Opened b s u (Refill.block b) Next.tableSP x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop((u.own cpu ∗ block (Refill.block b) 4096 (fun _ => 0)) ∗
        real.pool (r.takeRange (Refill.block b) 4096).free) reloadRows (target b)
      iprop(∃ t : State, ⌜Reloaded img b s t r (Refill.block b) x⌝ ∗ t.own cpu ∗
        remaining b real r (Refill.block b)) := by
  have first := series (rsw := rsw) (real := real) cpu hc image p cov ram elf.table ordinary hit
    fund src prior segment h ro cell region ok out
  apply first.bind (own := fun v : State => iprop(v.own cpu ∗ used real r (Refill.block b)))
  intro v done
  have last := advance (rsw := rsw) (real := real) cpu hc image p cov ram elf ordinary hit
    fund src prior ok done
  have finish := follow (rsw := rsw) cpu hc image p cov ram last
  apply finish.consequence .rfl
  iintro ⟨%t,%post,H⟩
  iexists t
  iframe H
  ipureintro
  exact ⟨v,done,post⟩

end M0.Runtime.Kspace.Table.Boot
