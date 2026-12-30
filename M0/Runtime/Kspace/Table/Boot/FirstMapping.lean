import M0.Runtime.Kspace.Table.Boot.ToForward
import M0.Runtime.Kspace.Table.DirectMap.Forward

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

theorem AtForward.ready (h : AtForward img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Forward.Ready t (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth) (direct 0) .third ∧
    jumpPc (t.regs.get 1) = DirectMap.returnPC := by
  obtain ⟨_,_,_,obj,space,sp,ra,base⟩ := h.fields p cov small
  have lvl : Cursor.Lock.byteLevel b.limit = Cursor.Dfs.Start.Depth.third.level := by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]
    rfl
  refine ⟨⟨sp,base,by decide +kernel,space (by decide +kernel),?_,?_,obj.start,
    by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
  · rw [←lvl]; exact obj.level
  · rw [←lvl]; exact obj.current
  rw [ra]
  decide +kernel

theorem FirstMapping.fields (h : FirstMapping img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 48 + 80) 8 (direct (2^30)) ∧
    t.regs.get 2 = Stack.addr cursorDepth ∧ t.regs.get 1 = DirectMap.returnPC := by
  obtain ⟨_,prior,post⟩ := h
  obtain ⟨held,parent,child,_,_,_,ra,_⟩ := prior.fields p cov small
  obtain ⟨_,one,two⟩ := post.edits
  have before : (physical (Stack.addr cursorDepth + (-8))).toNat + 8 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have after : (physical (Stack.addr cursorDepth + 48 + 80)).toNat + 8 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have bound := Cursor.Dfs.Root.stackBelow
  obtain ⟨_,_,⟨_,done,_⟩,_⟩ := prior
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := done
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have lo := Nat.le_trans bound (closed.frame.afterDataAt p 0 (by decide))
  have hi := Nat.le_trans bound (held.frame.afterDataAt p 0 (by decide))
  refine ⟨(held.keep p one before).keep p two after,
    two.keep (one.keep parent (.inl (Nat.le_trans before lo))) (.inl (Nat.le_trans after lo)),
    two.keep (one.keep child (.inl (Nat.le_trans before hi))) (.inl (Nat.le_trans after hi)),
    ?_,post.stack,post.ra.trans ra⟩
  have value := post.value
  rw [Forward.directStart] at value
  exact value

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem mapFirst (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word) :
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
