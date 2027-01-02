import M0.Runtime.Kspace.Table.Boot.Commit
import M0.Runtime.Kspace.Table.Boot.Retain
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return

/-! Return to replace_cur_entry after installing the first 1 GiB
leaf. The output retains the live cursor lock and separates the
modified child from the pages that are still entirely zero. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

def publishRows := installRows ++ DirectMap.PTE.Return.rows

def Published (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u v, DirectMap.Replace.Post s u (a+4096) cursorDepth b.limit 0 ∧
    Written img b s v r a x word ∧ Return.Post v t u.regs ∧
    Report.Word t.mem (physical (Setup.parent cursorDepth + 8)) 1 4

theorem Published.fields (h : Published img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    Report.Word t.mem (physical (Setup.parent cursorDepth + 8)) 1 4 ∧
    t.regs.get 1 = DirectMap.Replace.returnPC ∧
    t.regs.get 2 = Setup.parent cursorDepth ∧
    t.regs.get 8 = DirectMap.Enter.sp cursorDepth + 24 ∧
    t.regs.get 9 = Stack.addr cursorDepth + 48 := by
  obtain ⟨u,v,prior,⟨_,encoded,addr⟩,back,tag⟩ := h
  obtain ⟨held,parent,child⟩ := encoded.headers p cov small addr
  rw [back.mem] at tag ⊢
  refine ⟨held,parent,child,tag,?_,?_,?_,?_⟩
  · rw [back.regs]; exact prior.ra
  · rw [back.regs]; exact prior.stack
  · rw [back.regs]; exact prior.receiver
  · rw [back.regs]; exact prior.cursor

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) publishRows DirectMap.Replace.returnPC
      iprop(∃ t : State, ⌜Published img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  apply (installLeaf (rsw := rsw) cpu hc image p cov ram h yes small isa).bind
    (own := fun v : State => iprop(v.own cpu ∗ mappedPage b real r a word))
  intro v written
  obtain ⟨z,encoded,address⟩ := written
  obtain ⟨u,prior,ready,tag⟩ := encoded.returnReady p cov small address
  obtain ⟨t,path,post⟩ := Return.run cpu hc image (Tree.access cpu hc b rsw) ready
  rw [Return.link prior] at path
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨u,v,prior,⟨z,encoded,address⟩,post,post.mem.symm ▸ tag⟩

end M0.Runtime.Kspace.Table.Boot
