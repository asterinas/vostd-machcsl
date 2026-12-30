import M0.Runtime.Kspace.Table.AllocEntry.Proof

/-! Apply the allocator-boundary contract to any entry assembled by
the root loop. No caller-specific stack depth or index is assumed. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8}
    {b : BootConfig} {img : Image}

theorem ready (args : Enter.Args s root (top d) idx value) (space : Walk.StackSpace s.mem)
    (room : Room d) (frame : Slot.Frame b root)
    (word : Report.Word s.mem (Slot.pa b root 0 + 3) 1 l) :
    Ready b s root d idx value l :=
  ⟨args.toInput,space,room,frame,word⟩

theorem Called.space (out : Called s t d l) (space : Walk.StackSpace s.mem) :
    Walk.StackSpace t.mem := fun hit => out.writes.has (space hit)

theorem Called.ro (out : Called s t d l) (room : Room d) (prior : ReadOnly img s.mem) :
    ReadOnly img t.mem :=
  Next.keepReadOnly out.writes prior room.below

theorem Called.levelWord (out : Called s t d l) (p : Plan b)
    (h : Ready b s root d idx value l) :
    Report.Word t.mem (Slot.pa b root 0 + 3) 1 l :=
  out.writes.keep h.level (h.room.away p h.frame)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s root d idx value l) (a : Allocate img s value l) :
    (contract (GF := GF) cpu s d l).Valid phys (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc bank p cov ram h a
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.AllocEntry
