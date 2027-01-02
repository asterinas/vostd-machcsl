import M0.Runtime.Kspace.Table.Boot.ToForward
import M0.Runtime.Kspace.Table.Boot.Install.Preserve

/-! The vacant mapping returns to the first direct-map loop iteration.
The position increases by one GiB while the physical PTE, descriptor
counts and the live child lock remain available to the caller. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

def mappingRows := forwardRows ++ Forward.rows

def FirstMapping (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ v, AtForward img b s v r a x word ∧
    Forward.Post v t (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth) (direct 0) .third

theorem FirstMapping.install (h : FirstMapping img b s t r a x word)
    (small : Cursor.wide b.limit = false) :
    Inspected img b s r a x ∧ ∃ z y, AtMap img b z r a x ∧
      Install.Post b s y (a+4096) 0 word 0 0 ∧ Install.Finished b z s y t (a+4096) 0 0 := by
  obtain ⟨v,⟨j,z,⟨w,published,out⟩,mapped,tail⟩,moved⟩ := h
  obtain ⟨u,y,prior,post,back⟩ := published.install small
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := published
  exact ⟨seen,z,y,mapped,post,j,v,⟨u,w,prior,back,back.mem,out⟩,tail,moved⟩

theorem AtForward.ready (h : AtForward img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Forward.Ready t (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth) (direct 0) .third ∧
    jumpPc (t.regs.get 1) = DirectMap.returnPC := by
  obtain ⟨_,_,_,obj,space,sp,ra,base⟩ := h.fields p cov small
  exact Install.forwardReady obj space sp ra base small

theorem FirstMapping.fields (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 48 + 80) 8 (direct (2^30)) ∧
    t.regs.get 2 = Stack.addr cursorDepth ∧ t.regs.get 1 = DirectMap.returnPC := by
  obtain ⟨seen,_,_,⟨_,_,mapped⟩,post,fin⟩ := h.install small
  obtain ⟨_,_,sent⟩ := mapped.trace
  obtain ⟨value,stack,ra,_⟩ := fin.fields sent.ra
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have diff : a ≠ a+4096 := fun eq =>
    (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq.symm)
  obtain ⟨held,parent,child⟩ := post.headers p (seen.childLock p cov small) closed.frame diff
    (seen.rootCount p cov small)
  have lo := Nat.le_trans Cursor.Dfs.Root.stackBelow (closed.frame.afterDataAt p 0 (by decide))
  have hi := Nat.le_trans Cursor.Dfs.Root.stackBelow (held.frame.afterDataAt p 0 (by decide))
  rw [Forward.directStart] at value
  exact ⟨held.keep p fin.stackWrites (Nat.le_refl _),fin.stackWrites.keep parent (.inl lo),
    fin.stackWrites.keep child (.inl hi),value,stack,ra⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem mapFirst (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) mappingRows DirectMap.returnPC
      iprop(∃ t : State, ⌜FirstMapping img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  apply (toForward (rsw := rsw) cpu hc image p cov ram h yes small isa).bind
    (own := fun v : State => iprop(v.own cpu ∗ mappedPage b real r a word))
  intro v installed
  obtain ⟨ready,exit⟩ := installed.ready p cov small
  obtain ⟨t,path,post⟩ := Forward.run cpu hc image (Tree.access cpu hc b rsw) ready
  rw [exit] at path
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨v,installed,post⟩

end M0.Runtime.Kspace.Table.Boot
