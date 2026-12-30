import M0.Runtime.Kspace.Table.Boot.Loop
import M0.Runtime.Kspace.Table.Boot.CursorStep
import M0.Runtime.Kspace.Table.Boot.ISA

/-! Reach the second CursorMut::map call from the first return.
The request occupies only the old argument area. The live cursor,
the child lock and the hardware page policy survive the writes. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} {real : BootImage}

def SecondRequest (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u, FirstMapping img b s u r a x word ∧ DirectMap.Loop.Sent u t cursorDepth secondPA (suffixBytes b)

theorem SecondRequest.progress (h : SecondRequest img b s t r a x word)
    (p : Plan b) (cov : Descriptor.covered b) :
    t.regs.get 20 = direct (t.regs.get 25) ∧ (t.regs.get 25).toNat = 2^31 ∧
    (t.regs.get 19).toNat + 2^31 = b.limit.toNat ∧ (t.regs.get 19).toNat < (suffixBytes b).toNat ∧
    (t.regs.get 19).toNat % 4096 = 0 := by
  obtain ⟨_,_,sent⟩ := h
  obtain ⟨afterCall,target,less,offset,_⟩ := sent.progress (suffixRange p cov) (suffixNonempty p)
  rw [secondPage p] at offset
  have nextPA : (t.regs.get 25).toNat = 2^31 := by rw [offset]; decide +kernel
  have total := afterCall.account
  have aligned := afterCall.bounds.aligned
  exact ⟨target,nextPA,by omega,less,by omega⟩

theorem SecondRequest.arguments (h : SecondRequest img b s t r a x word) (p : Plan b) :
    t.regs.get 10 = Stack.addr cursorDepth + 48 ∧ t.regs.get 11 = Stack.addr cursorDepth + 208 ∧
    t.regs.get 1 = DirectMap.returnPC ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 208) 1 1 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 209) 1 3 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 210) 2 0x304 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 212) 1 2 ∧
    PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 216) 8 (2^30) := by
  obtain ⟨_,_,_,_,_,sent⟩ := h
  rw [secondPage p] at sent
  exact ⟨sent.cursor,sent.arg,sent.ra,sent.present,sent.level,sent.flags,sent.kind,sent.address⟩

theorem SecondRequest.retained (h : SecondRequest img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : PTE.Encode.ISA s.mem word) :
    Cursor.New.Return.Positioned t.mem (a+4096) b.limit cursorDepth
      (Stack.addr cursorDepth + 48) (direct secondPA) ∧
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    PTE.Encode.ISA t.mem word ∧ Slot.Frame b a := by
  obtain ⟨_,firstCall,_,_,same,sent⟩ := h
  have cursor := firstCall.cursor p cov small
  have kept := firstCall.isa p cov small isa
  obtain ⟨held,parent,child,_⟩ := firstCall.fields p cov small
  obtain ⟨_,⟨_,_,⟨_,done,_⟩,_⟩,_⟩ := firstCall
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := done
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  rw [←same] at cursor kept held parent child
  obtain ⟨lock,rootCount,childCount⟩ := sent.metadata cursorRoom p closed.frame held parent child
  exact ⟨cursor.afterInvoke cursorRoom sent,lock,rootCount,childCount,sent.isa cursorRoom kept,
    closed.frame⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem secondRequest (h : FirstMapping img b s u r a x word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Binary.path phys K cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) DirectMap.Loop.rows KA.cursorMap
      iprop(∃ t : State, ⌜SecondRequest img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  obtain ⟨t,path,out⟩ := DirectMap.Loop.run cpu hc image access (h.loopReady p cov small)
    (suffixRange p cov)
  rw [DirectMap.Loop.targetPC,ite_eq_right (suffixNonempty p)] at path
  rw [DirectMap.Loop.Post,ite_eq_right (suffixNonempty p)] at out
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨u,h,out⟩

end M0.Runtime.Kspace.Table.Boot
