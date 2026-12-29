import M0.Runtime.Metadata.Fill.Proof
import M0.Runtime.Metadata.Fill.Write
import M0.Runtime.Metadata.Claim.Link
import M0.Runtime.Metadata.Unused.Link
import M0.Runtime.Metadata.Borrow.Slot.Link

/-! The first and repeated LR/SC loops use the same publication rule.
The data addresses are reached through the descriptor translation
established earlier, independently of the direct-map address of RAM. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open Iris Iris.BI Iris.ProofMode
open Claim (Kind)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {q : SegmentKind} {dst : PAddr} {s t : State} {k : Kind} {b : BootConfig} {a : PAddr} {x : Scan.Interval}

theorem first (p : Plan b) (post : Unused.PostAt q dst b x s t) (cell : Slot.Cell b s.mem x.lo) :
    ReadyAt q .first b t x.lo :=
  ⟨post.frame,post.cell p post.frame cell,post.addr,post.sentinel,post.descriptor,
    (by intro e; contradiction),(by intro e; contradiction)⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {rsw : Nat → BitVec 2}

theorem pathWithAt (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Access cpu cfg K) (ref : Claim.Dynamic cpu cfg K (Slot.va a 5) (Slot.pa b a 5))
    (data : Claim.Dynamic cpu cfg K (Slot.va a 6) (Slot.pa b a 6)) (h : ReadyAt q k b s a) :
    Binary.path phys K cpu cfg (Claim.entryAt q k) (s.own cpu) (rowsAt q k) (exitPCAt q k)
      ((done q k b s a).own cpu) := by
  have claim := Claim.machineAt q cpu hc access ref h.claim
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (prepareRun q k (reserved k b s a))
  have putTable := store cpu hc access (s := loaded q k b s a) data (dataPCAt q k) (table k)
    (baseReg k) 17 48 q.vtable (h.address 6 48) h.value h.vslot
    (by cases k <;> rfl) (by cases k <;> cases q <;> decide +kernel)
  have fencePath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (releaseRun q k (written q k b s a))
  have putCount := store cpu hc access (s := written q k b s a) ref (dataPCAt q k+8) (publish k)
    (baseReg k) 16 40 1 (h.address 5 40) h.one h.refslot
    (by cases k <;> rfl) (by cases k <;> cases q <;> decide +kernel)
  rw [show (table k).npc (dataPCAt q k) = dataPCAt q k+4 by cases k <;> cases q <;> kernel_rfl] at putTable
  rw [show (publish k).npc (dataPCAt q k+8) = exitPCAt q k by cases k <;> cases q <;> kernel_rfl] at putCount
  exact (claim.append setup).append ((putTable.append fencePath).append putCount)

theorem pathAt (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt q k b s a) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Claim.entryAt q k)
      (s.own cpu) (rowsAt q k) (exitPCAt q k) ((done q k b s a).own cpu) :=
  pathWithAt cpu hc bank (Tree.access cpu hc b rsw)
    (Slot.dynamic cpu hc p cov ram h.frame 5 (by decide))
    (Slot.dynamic cpu hc p cov ram h.frame 6 (by decide)) h

theorem validAt (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt q k b s a) :
    (contractAt (GF := GF) cpu q k b s a).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply Binary.path.consequence (pathAt (rsw := rsw) cpu hc bank p cov ram h) .rfl
  iintro H
  iexists done q k b s a
  iframe H
  ipureintro
  exact postOf p h

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready k b s a) :
    (contract (GF := GF) cpu k b s a).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  validAt cpu hc bank p cov ram h

end M0.Runtime.Metadata.Fill
