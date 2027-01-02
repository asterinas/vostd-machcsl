import M0.Runtime.Kspace.Table.Boot.Reload
import M0.Runtime.Kspace.Table.Clear.Available
import MachCSL.Binary.Bind

/-! A successful root allocation is safe to clear if the page is
both owned and reachable in the boot direct map. Otherwise preserve
the RAM pool and expose the exact arguments at the memset entry. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode

variable {z : State} {real : BootImage}

def afterClaim := Clear.rows ++ (protectedRows ++ reloadRows)
def rows := Claim.rows ++ afterClaim

def exitPC (b : BootConfig) (a : PAddr) := if Writable a then target b else KA.memset

def Stop (b : BootConfig) (s t : State) (a sp : PAddr) :=
  ∃ u, Claim.Post b s u a (sp+8) ∧ t = Clear.called u a ∧
    Memset.Args t.regs a Clear.exitPC 4096

def Result (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  if Writable a then Reloaded img b s t r a x else Stop b s t a Next.tableSP

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def resources (b : BootConfig) (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  if Writable a then remaining b real r a
  else real.pool r.free

variable {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem proceed (elf : Kspace.ImageOK img) (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s) (segment : CapturedSegment b s) (eq : a = Refill.block b)
    (h : Client b s a Next.tableSP x) (ro : ReadOnly img s.mem)
    (cell : ∃ mask, DirectMap.PTE.Encode.ISA s.mem mask b.harts)
    (claim : Claim.Post b s u a (Next.tableSP+8)) (args : Clear.Prepared b.ram u a Next.tableSP)
    (fund : Captured.Supply b (Mapping.remaining b) r) (valid : Writable a)
    (free : available r.free a 4096) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Clear.entry
      iprop(u.own cpu ∗ real.pool r.free) afterClaim (target b)
      iprop(∃ t : State, ⌜Reloaded img b s t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  obtain ⟨gp,counter,space⟩ := retained p h claim
  have access := Tree.access cpu hc b rsw
  have clear := Clear.fromPool cpu hc image access ram args free real
  apply clear.bind (own := fun (v : State) => iprop(v.own cpu ∗ block a 4096 (fun _ => 0) ∗
    real.pool (r.takeRange a 4096).free))
  intro v done code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage,Hpool⟩,HΦ⟩
  have proof := unlocked (GF := GF) h claim
  rw [← done.mem] at proof
  ihave %flag := proof $$ Hm
  obtain ⟨y,word,zero⟩ := flag
  rw [done.mem] at word
  obtain ⟨w,first,held⟩ := start (rsw := rsw) cpu hc image p cov ram h.ready.frame args
    (by rw [stack]; exact room.frame) space gp counter done word zero
  subst a
  have last := reload (rsw := rsw) (real := real) cpu hc image p cov ram elf ordinary hit fund
    src prior segment h ro cell args.region valid (u := w) ⟨u,v,claim,done,held⟩
  have run := (first.frame _).append last code ok
  unfold Guard.entry Binary.resumeAt State.own at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage Hpool HΦ

theorem run (elf : Kspace.ImageOK img) (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s) (segment : CapturedSegment b s) (eq : a = Refill.block b)
    (h : Client b s a Next.tableSP x) (ro : ReadOnly img s.mem)
    (cell : ∃ mask, DirectMap.PTE.Encode.ISA s.mem mask b.harts)
    (supply : Captured.Supply b (Mapping.remaining b) r)
    (candidate : Clear.Candidate b (Mapping.remaining b) a) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Claim.entry
      iprop(s.own cpu ∗ real.pool r.free) rows (exitPC b a)
      iprop(∃ t : State, ⌜Result img b s t r a x⌝ ∗ t.own cpu ∗ resources b real r a) := by
  obtain ⟨u,path,claim⟩ := Claim.run (rsw := rsw) cpu hc image p cov ram h.ready
  rw [h.ret,show jumpPc Dispatch.returnPC = Clear.entry by decide +kernel] at path
  apply (path.frame (real.pool r.free)).append
  have args := arguments h claim
  unfold exitPC Result resources
  by_cases ok : Writable a
  · simp only [ite_eq_left ok]
    exact proceed cpu hc image p cov ram elf ordinary hit src prior segment eq h ro cell claim
      (candidate.prepare args ok.2) supply ok
      (candidate.owned p supply ok.1)
  simp only [ite_eq_right ok]
  have call := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw)
    _ _ _ _ _ (Clear.call args h.ready.frame.aligned)
  have sub : Clear.extra ⊆ afterClaim := fun _ hi =>
    List.mem_append_left _ (List.mem_append_left _ hi)
  have last : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Clear.entry (u.own cpu)
      afterClaim KA.memset ((Clear.called u a).own cpu) := Replay.Program.embedTransition call sub
  apply (last.frame (real.pool r.free)).consequence .rfl
  iintro H
  iexists Clear.called u a
  iframe H
  ipureintro
  exact ⟨u,claim,rfl,Clear.arguments u a⟩

end M0.Runtime.Kspace.Table.Boot
