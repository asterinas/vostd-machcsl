import M0.Runtime.Kspace.Table.Boot.Second
import M0.Runtime.Kspace.Table.DirectMap.Enter.Link

/-! Re-enter the same mapping function at a nonzero offset. Only the
same-level path is needed for this request. The next operation will
look up the guarded PTE, which is still untouched at this checkpoint. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32} {real : BootImage}

theorem SecondRequest.ready (h : SecondRequest img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : PTE.Encode.ISA s.mem word) :
    DirectMap.Enter.Ready t (a+4096) cursorDepth b.limit secondPA := by
  have obj := (h.retained p cov small isa).1.object
  obtain ⟨_,_,_,_,_,sent⟩ := h
  have same : DirectMap.Loop.selected secondPA (suffixBytes b) = .large (DirectMap.first b.limit) := by
    rw [secondPage p,DirectMap.first,small]
    rfl
  rw [same] at sent
  exact DirectMap.Enter.fromRequest cursorRoom (suffixRange p cov) (by decide +kernel)
    (suffixNonempty p) same sent obj

def SecondCheck (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u, SecondRequest img b s u r a x word ∧
    DirectMap.Enter.Post u t (a+4096) cursorDepth b.limit secondPA

theorem SecondCheck.fields (h : SecondCheck img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : PTE.Encode.ISA s.mem word) :
    t.regs.get 10 = direct secondPA ∧ t.regs.get 12 = suffixBytes b ∧
    Cursor.New.Return.Object t.mem (a+4096) b.limit cursorDepth
      (Stack.addr cursorDepth + 48) (direct secondPA) ∧
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    PTE.Encode.ISA t.mem word := by
  obtain ⟨u,req,post⟩ := h
  obtain ⟨_,held,root,child,cell,frame⟩ := req.retained p cov small isa
  have below : (physical (DirectMap.Enter.sp cursorDepth)).toNat + 160 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have keep : PreservesData u.mem t.mem := by
    intro q k val prev lo _ _
    exact post.writes.keep prev (.inl (Nat.le_trans below lo))
  have parent := frame.afterDataAt p 0 (by decide)
  have sub := held.frame.afterDataAt p 0 (by decide)
  exact ⟨post.start,post.size,post.object,held.keep p post.writes below,
    post.writes.keep root (.inl (Nat.le_trans below (Nat.le_trans Cursor.Dfs.Root.stackBelow parent))),
    post.writes.keep child (.inl (Nat.le_trans below (Nat.le_trans Cursor.Dfs.Root.stackBelow sub))),
    keep.isa cell⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem secondCheck (h : SecondRequest img b s u r a x word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (isa : PTE.Encode.ISA s.mem word) :
    Binary.path phys K cpu cfg KA.cursorMap
      iprop(u.own cpu ∗ mappedPage b real r a word) DirectMap.Enter.rows DirectMap.Enter.exitPC
      iprop(∃ t : State, ⌜SecondCheck img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  obtain ⟨t,path,out⟩ := DirectMap.Enter.run cpu hc image access (h.ready p cov small isa)
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨u,h,out⟩

end M0.Runtime.Kspace.Table.Boot
