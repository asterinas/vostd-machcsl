import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Release

/-! Continue a finished descriptor mapping through the region search
and up to the next cursor constructor. A nonempty remainder resumes at
the original cursor-map call with all its resources intact. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s u v z : State} {a word parent : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def endpoint (b : BootConfig) :=
  if (following b).bytes = 0 then exitPC else KA.cursorMap

def program := DescriptorMap.program ++ kernelRows

structure Checked (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : ∃ v, Result img b s v r a x word parent ∧
    if (following b).bytes = 0 then
      Called v z cursorDepth KA.linked.physBase kernelLength KA.linked.offset
    else z = v

theorem Checked.more (h : Checked img b s z r a x word parent)
    (live : (following b).bytes ≠ 0) : Chain.Sent z (following b) := by
  obtain ⟨v,prev,tail⟩ := h.trace
  rw [ite_eq_right live] at tail
  subst z
  exact prev.more live

theorem Checked.done (h : Checked img b s z r a x word parent)
    (last : (following b).bytes = 0) :
    ∃ v, Result img b s v r a x word parent ∧
      Called v z cursorDepth KA.linked.physBase kernelLength KA.linked.offset := by
  obtain ⟨v,prev,tail⟩ := h.trace
  rw [ite_eq_left last] at tail
  exact ⟨v,prev,tail⟩

theorem Checked.level (h : Checked img b s z r a x word parent)
    (last : (following b).bytes = 0) :
    z.regs.get 18 = KA.kernelBase ∧ z.regs.get 19 = kernelLength ∧ z.regs.get 15 = 1 := by
  obtain ⟨_,_,call⟩ := h.done last
  exact kernelLevel call

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)

include hc image p in
theorem again (h : Result img b s v r a x word parent) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (checkpoint b)
      (v.own cpu) kernelRows (endpoint b) (z.own cpu) ∧ Checked img b s z r a x word parent := by
  by_cases last : (following b).bytes = 0
  · obtain ⟨z,path,out⟩ := runKernel cpu hc image (Tree.access cpu hc b rsw)
      (h.fields p last) cursorRoom (h.done p last).1 (h.space last)
    rw [checkpoint,endpoint,ite_eq_left last,ite_eq_left last]
    exact ⟨z,path,v,h,by rw [ite_eq_left last]; exact out⟩
  rw [checkpoint,endpoint,ite_eq_right last,ite_eq_right last]
  exact ⟨v,Replay.Program.embedTransition (Binary.done cpu cfg KA.cursorMap (v.own cpu))
    (List.nil_subset _),v,h,by rw [ite_eq_right last]⟩

include hc image p cov ram in
theorem verify (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) program (endpoint b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Checked img b s z r a x word parent⌝ ∗
        z.own cpu ∗ output b real r a word parent) := by
  have first := DescriptorMap.verify (rsw := rsw) (real := real) cpu hc image p cov ram
    elf h small isa region
  refine first.append ?_
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%v,%result,Hown⟩,HΦ⟩
  obtain ⟨z,path,out⟩ := again (rsw := rsw) cpu hc image p result
  have combined : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (checkpoint b)
      iprop(v.own cpu ∗ output b real r a word q) kernelRows (endpoint b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Checked img b s z r a x word parent⌝ ∗
        z.own cpu ∗ output b real r a word parent) := by
    apply (path.frame _).consequence .rfl
    iintro H
    iexists q,z
    iframe H
    ipureintro
    exact out
  iapply combined prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
