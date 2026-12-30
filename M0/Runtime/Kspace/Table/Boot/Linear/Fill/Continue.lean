import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Pages

/-! Link the first-leaf proof to the same-level loop, preserving the
aligned descriptor-cursor path and the mixed-tail allocator result. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem follow (elf : Kspace.Next.ImageOK img) (h : Advanced img b s t r a x word)
    (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (nextPC b)
      iprop(t.own cpu ∗ finalPages b real r a word) allRows (endPC b)
      iprop(∃ z : State, ⌜Final img b s z r a x word⌝ ∗ z.own cpu ∗ owned b real r a word) := by
  have base := Cursor.Range.ofPlan p cov
  unfold nextPC endPC finalPages owned
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero]
    have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg KA.cursorNew iprop(t.own cpu ∗ pages b real r a word)
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply path.consequence .rfl
    iintro H
    iexists t
    iframe H
    ipureintro
    exact ⟨base,t,h,by rw [ite_eq_left zero]⟩
  simp only [ite_eq_right zero]
  obtain ⟨_,u,entry,out⟩ := h.partialPage zero
  have path := fill (rsw := rsw) (real := real) cpu hc image p cov ram elf entry small zero out
  apply Replay.Program.embedTransition _ (fun _ hit => List.mem_append_left nextRows hit)
  apply path.consequence
  · iintro ⟨Ht,Hp⟩
    icases separate b real r a word $$ Hp with ⟨Hc,Ho⟩
    iframe Ht Hc Ho
  iintro ⟨%z,%done,Hz,Hc,Ho⟩
  iexists z
  iframe Hz Hc Ho
  ipureintro
  exact ⟨base,t,h,by rw [ite_eq_right zero]; exact done⟩

theorem advance (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : PTE.Encode.ISA s.mem word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) allRows (endPC b)
      iprop(∃ t : State, ⌜Final img b s t r a x word⌝ ∗ t.own cpu ∗ owned b real r a word) := by
  have path := Linear.advance (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa
  have full := path.bind (own := fun v : State => iprop(v.own cpu ∗ finalPages b real r a word))
    (fun _ out => follow cpu hc image p cov ram elf out small)
  exact Replay.Program.embedTransition full fun _ hit => (List.mem_append.mp hit).elim id id

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
