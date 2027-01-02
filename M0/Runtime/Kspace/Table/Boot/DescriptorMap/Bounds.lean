import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Publish
import M0.Runtime.Kspace.Table.Largest.Caller.Link

/-! Recover both endpoints of the backing allocation. Equal lengths
alone would not justify passing the physical base to largest_pages. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

abbrev base (b : BootConfig) := (Track.region b).base
abbrev length (b : BootConfig) := Descriptor.amount b
abbrev Backed (b : BootConfig) := Descriptor.Region b (base b)

theorem arguments (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Largest.Valid (base b) (descriptorStart b) (length b) ∧
      (length b).toNat ≤ (length b + base b).toNat := by
  obtain ⟨start,_,_,_,_⟩ := descriptorRange p small
  obtain ⟨above,ordered,_⟩ := interval p small
  have aligned := (FrameMeta.trackedBounds b.ram).2.2
  have fits := Nat.lt_of_le_of_lt region.inside.2 p.valid.top
  have size : (length b).toNat = FrameMeta.bytesFor b.ram := (Descriptor.sizes p.valid).2.2.2.1
  refine ⟨⟨by rw [start]; omega,region.aligned,?_,by omega,?_⟩,?_⟩
  · rw [size,FrameMeta.bytesFor]; omega
  · rw [BitVec.add_comm]; exact ordered
  rw [BitVec.toNat_add,size,Nat.add_comm,Nat.mod_eq_of_lt fits]
  omega

variable {g : Cursor.New.Pack.Guard} {inv : Cached.Inventory}

theorem Published.registers (h : Published img b s z r a x word child g inv) (p : Plan b)
    (small : Cursor.wide b.limit = false) :
    z.regs.get 2 = Stack.addr cursorDepth ∧ z.regs.get 9 = base b ∧
    z.regs.get 18 = length b + base b ∧ z.regs.get 19 = descriptorStart b ∧
    z.regs.get 20 = length b := by
  obtain ⟨_,_,q,done,_,ret⟩ := h.trace
  obtain ⟨v,call,previous⟩ := done.endpoints p small
  obtain ⟨u,out,bounds⟩ := call.setup
  have both : DirectMap.savedBounds u = physicalBounds b a := bounds.trans previous
  have left : u.regs.get 9 = base b := congrArg Prod.fst both
  have right : u.regs.get 18 = length b + base b := congrArg (fun p => p.2.1) both
  have amount : DirectMap.Next.length u.regs = length b := by
    rw [DirectMap.Next.length,left,right,BitVec.add_sub_cancel]
  exact ⟨(ret.regs 2 (by decide)).trans out.stack,
    (ret.regs 9 (by decide)).trans ((out.keeps 9 (by decide)).trans left),
    (ret.regs 18 (by decide)).trans ((out.keeps 18 (by decide)).trans right),
    (ret.regs 19 (by decide)).trans (out.beginAt.trans (descriptorBase p)),
    (ret.regs 20 (by decide)).trans (out.size.trans amount)⟩

theorem Published.rootValue (h : Published img b s z r a x word child g inv) (p : Plan b)
    (small : Cursor.wide b.limit = false) : z.regs.get 8 = Slot.va a 0 := by
  obtain ⟨_,_,_,done,_,ret⟩ := h.trace
  obtain ⟨_,call,previous⟩ := done.endpoints p small
  obtain ⟨_,out,bounds⟩ := call.setup
  exact (ret.regs 8 (by decide)).trans ((out.keeps 8 (by decide)).trans
    (congrArg (fun v => v.2.2) (bounds.trans previous)))

theorem Published.ready (h : Published img b s z r a x word child g inv) (p : Plan b)
    (small : Cursor.wide b.limit = false) :
    ∃ tag w x y, Cursor.Copy.Ready z cursorDepth tag w x y := by
  obtain ⟨v,w,q,done,pack,out⟩ := h.trace
  have req := done.request p small
  exact ⟨_,_,_,_,Cursor.Copy.fromCallerAt cursorRoom req.stack pack out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
