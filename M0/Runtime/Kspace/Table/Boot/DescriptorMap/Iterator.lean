import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Copy

/-! The successful descriptor request has returned an iterator over
the allocated physical bytes. Both the live cursor and the parent lock
survive the call. The first page-size selection follows next. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

def iteratorRows := copyRows ++ Largest.rows

variable {g : Cursor.New.Pack.Guard} {inv : Cached.Inventory}

structure Iterating (img : Image) (b : BootConfig) (s t : State) (a child word : PAddr)
    (g : Cursor.New.Pack.Guard) (inv : Cached.Inventory) : Prop where
  trace : ∃ u, Copied img b s u a child word g inv ∧
    Largest.Post u t cursorDepth (cursorDepth+8) (base b) (descriptorStart b) (length b)

theorem Iterating.live (h : Iterating img b s t a child word g inv) (p : Plan b) :
    cursor b t.mem child g ∧ Supply img b t.mem a child word g inv ∧ t.regs.get 3 = KA.cpuLocal ∧
    Largest.Iterator t.mem (cursorDepth+8) (base b) (descriptorStart b) (length b) ∧
    t.regs.get 2 = Stack.addr cursorDepth ∧ Walk.StackSpace t.mem := by
  obtain ⟨u,copy,iter⟩ := h.trace
  obtain ⟨m,push,write⟩ := iter.edits
  have held := copy.supply.stack p push (by decide +kernel)
  have first := DirectMap.objectKeepAt cursorRoom copy.object push (by decide +kernel)
  exact ⟨DirectMap.objectKeepAt cursorRoom first write (by decide +kernel),
    held.stack p write (by decide +kernel),(iter.kept 3 (by decide)).trans copy.gp,
    iter.iter,iter.stack,iter.space⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem makeIterator (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Published img b s z r a x word child g inv) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Next.returnPC
      (z.own cpu) iteratorRows Largest.Caller.returnPC
      iprop(∃ v : State, ⌜Iterating img b z v a child word g inv⌝ ∗ v.own cpu) := by
  have before := copy (rsw := rsw) cpu hc image p ram small h
  refine before.bind (own := fun q : State => q.own cpu) ?_
  intro q out
  obtain ⟨ready,ra⟩ := out.ready p small region
  obtain ⟨v,path,post⟩ := Largest.run cpu hc image (Tree.access cpu hc b rsw) ready
  have ret : jumpPc (q.regs.get 1) = Largest.Caller.returnPC := by rw [ra]; decide +kernel
  rw [ret] at path
  apply path.consequence .rfl
  iintro Hv
  iexists v
  iframe Hv
  ipureintro
  exact ⟨q,out,post⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
