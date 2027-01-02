import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Iterator
import M0.Runtime.Kspace.Table.Largest.Next.Link

/-! Select and pass the first descriptor mapping to CursorMut::map.
The iterator consumes a strictly positive prefix of the backing store.
The enclosing cursor retains its original bounds and guard. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

abbrev width (b : BootConfig) := DirectMap.largest (base b) (descriptorStart b) (length b)
abbrev Fits (b : BootConfig) := DirectMap.Page.base.Fits (base b) (descriptorStart b) (length b)

theorem fits (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Fits b ∧ descriptorStart b ≠ 0 ∧
    (base b).toNat + (length b).toNat < 2^64 ∧
    (descriptorStart b).toNat + (length b).toNat < 2^64 := by
  have ok := (arguments p small region).1
  have positive : 0 < (length b).toNat := (descriptorRange p small).2.1
  have mult := ok.multiple
  have anchor := ok.kernel
  have endAt := Nat.lt_of_le_of_lt region.inside.2 p.valid.top
  have ordered := ok.ordered
  rw [BitVec.toNat_add] at ordered
  have size : (length b).toNat = FrameMeta.bytesFor b.ram := (Descriptor.sizes p.valid).2.2.2.1
  exact ⟨DirectMap.Page.fits_iff.mpr ⟨by change 4096 ≤ _; omega,ok.physicalAligned,
    ok.virtualAligned⟩,by intro h; rw [h] at anchor; contradiction,
    by rw [size]; exact endAt,by omega⟩

structure Request (img : Image) (b : BootConfig) (t : State) (a child word : PAddr)
    (g : Pack.Guard) (inv : Cached.Inventory) : Prop where
  object : cursor b t.mem child g
  supply : Supply img b t.mem a child word g inv
  gp : t.regs.get 3 = KA.cpuLocal
  root : t.regs.get 8 = Slot.va a 0
  call : ∃ s, Largest.Next.Post s t cursorDepth (base b) (descriptorStart b) (length b)

theorem Request.progress (h : Request img b t a child word g inv)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    (t.regs.get 9).toNat + (width b).width = (length b).toNat ∧
    (t.regs.get 9).toNat < (length b).toNat ∧
    (t.regs.get 18).toNat = (descriptorStart b).toNat + (width b).width ∧
    (t.regs.get 23).toNat = (base b).toNat + (width b).width := by
  obtain ⟨_,call⟩ := h.call
  obtain ⟨ok,_,pa,va⟩ := fits p small region
  exact call.progress ok pa va

theorem Iterating.request (h : Iterating img b s t a child word g inv) (p : Plan b)
    (out : Largest.Next.Post t z cursorDepth (base b) (descriptorStart b) (length b)) :
    Request img b z a child word g inv := by
  obtain ⟨obj,supply,gp,_⟩ := h.live p
  obtain ⟨v,_,sent,same,kept⟩ := out.trace
  obtain ⟨_,copy,iter⟩ := h.trace
  rw [← same] at obj supply
  exact ⟨DirectMap.objectKeepAt cursorRoom obj sent.writes (by decide +kernel),
    supply.stack p sent.writes (by decide +kernel),
    (sent.keeps 3 (by decide +kernel)).trans (kept.trans gp),
    out.root.trans ((iter.kept 8 (by decide)).trans copy.root),t,out⟩

def firstRows := iteratorRows ++ Largest.Next.rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem first (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Published img b s z r a x word child g inv) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Next.returnPC
      (z.own cpu) firstRows KA.cursorMap
      iprop(∃ v : State, ⌜Request img b v a child word g inv⌝ ∗ v.own cpu) := by
  have before := makeIterator (rsw := rsw) cpu hc image p ram small region h
  refine before.bind (own := fun v : State => v.own cpu) ?_
  intro v out
  obtain ⟨_,_,_,iter,stack,space⟩ := out.live p
  obtain ⟨fit,nz,_⟩ := fits p small region
  have ready : Largest.Next.Ready v cursorDepth (base b) (descriptorStart b) (length b) :=
    ⟨stack,space,cursorRoom,iter,fit,nz⟩
  obtain ⟨u,path,req⟩ := Largest.Next.run cpu hc image (Tree.access cpu hc b rsw) ready
  apply path.consequence .rfl
  iintro Hu
  iexists u
  iframe Hu
  ipureintro
  exact out.request p req

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
