import M0.Runtime.Kspace.Table.Loop.Spec

/-! The first successful branch reaches the real allocator. A valid PTE
or the last level takes the None-return path and reaches unwrap_failed
without calling the allocator or modifying the root page. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem request (h : Point b s root d i l) (hi : i < 512) (inner : l ≠ 1)
    (empty : Enter.selected f i &&& 1 = 0) (ro : ReadOnly img s.mem) (elf : Next.ImageOK img) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop(s.own cpu ∗ block root 4096 f) requestRows Next.allocator
      iprop(t.own cpu ∗ block root 4096 f) ∧ Requested b s t root d i f l := by
  obtain ⟨u,body,entered⟩ := Enter.iterate cpu hc image (Tree.access cpu hc b rsw) ram
    h.live h.region h.slot.aligned hi f
  have ready := h.ready p entered
  obtain ⟨t,invoke,called⟩ := AllocEntry.run (rsw := rsw) cpu hc image p cov ram ready
    (img := img) ⟨inner,empty,Next.keepReadOnly entered.writes ro h.below,elf⟩
  exact ⟨t,body.append (invoke.frame _),⟨u,entered,ready,called⟩⟩

theorem reject (h : Point b s root d i l) (hi : i < 512)
    (stop : l = 1 ∨ Enter.selected f i &&& 1 ≠ 0) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop(s.own cpu ∗ block root 4096 f) (rejectRows l) Advance.failPC
      iprop(t.own cpu ∗ block root 4096 f) ∧ Rejected s t root d i f := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,body,entered⟩ := Enter.iterate cpu hc image access ram h.live h.region h.slot.aligned hi f
  obtain ⟨v,call,unchanged⟩ := AllocEntry.skip (rsw := rsw) cpu hc image p cov ram
    (h.ready p entered) stop
  rw [entered.args.ra,show jumpPc Enter.resumePC = Advance.entry by decide +kernel] at call
  have one := (unchanged.restored 19 (by decide)).trans entered.live.one
  obtain ⟨t,last,failed⟩ := Advance.reject cpu hc image access (s := v) one
    (by rw [unchanged.result]; decide)
  exact ⟨t,(body.append (call.frame _)).append (last.frame _),⟨u,v,entered,unchanged,failed⟩⟩

end M0.Runtime.Kspace.Table.Loop
