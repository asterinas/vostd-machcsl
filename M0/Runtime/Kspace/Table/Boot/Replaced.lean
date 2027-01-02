import M0.Runtime.Kspace.Table.Boot.AfterWrite
import M0.Runtime.Kspace.Table.DirectMap.Replace.Return

/-! Return from replace_cur_entry to the mapping routine, keeping
the modified page and the caller's restored register values. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

def replacedRows := publishRows ++ Replace.Return.rows

def Replaced (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ v, Published img b s v r a x word ∧ Replace.Return.Post v t s.regs cursorDepth

theorem Inspected.link (h : Inspected img b s r a x) (small : Cursor.wide b.limit = false) :
    jumpPc (s.regs.get 1) = Branch.replaceReturn := by
  obtain ⟨_,_,_,_,_,_,branch⟩ := h
  rw [branch.ra,small]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem replaced (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) replacedRows Branch.replaceReturn
      iprop(∃ t : State, ⌜Replaced img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  apply (publish (rsw := rsw) cpu hc image p cov ram h yes small isa).bind
    (own := fun v : State => iprop(v.own cpu ∗ mappedPage b real r a word))
  intro v installed
  obtain ⟨t,path,out⟩ := Replace.Return.run cpu hc image (Tree.access cpu hc b rsw)
    (installed.returnReady p cov small)
  rw [h.link small] at path
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨v,installed,out⟩

end M0.Runtime.Kspace.Table.Boot
