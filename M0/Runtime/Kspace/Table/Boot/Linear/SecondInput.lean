import M0.Runtime.Kspace.Table.Boot.Linear.Deeper

/-! The second alloc_if_none call uses the guard just installed at
level two. Its level byte comes from the initialized child descriptor
and its valid bit comes from the first slot of the cleared page. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {n : BitVec 16}

def secondRef := Check.guardAt (.large .second) cursorDepth + 8

def secondTest (w : State) (child : PAddr) :=
  AllocEntry.tested w callDepth child 2 0 entrySP secondRef

def secondCall (img : Image) (w : State) (child : PAddr) :=
  dispatched img w child secondRef 2

theorem Inventory.afterResume (hold : Inventory img b t.mem r a word n) (p : Plan b)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) .third) :
    Inventory img b z.mem r a word n := by
  obtain ⟨_,level,guard⟩ := post.writes
  exact (hold.stack p level (by decide +kernel)).stack p guard (by decide +kernel)

theorem Deeper.inventory (deep : Deeper b z w child) (p : Plan b)
    (hold : Inventory img b z.mem r a word n) : Inventory img b w.mem r a word n := by
  obtain ⟨_,down,entry⟩ := deep.trace
  rw [← down.mem] at hold
  exact hold.stack p entry.writes (by decide +kernel)

theorem Deeper.descriptor (deep : Deeper b z w child)
    (desc : PadIntegral.Read imageBank z.mem secondRef 8 (Slot.va child 0)) :
    PadIntegral.Read imageBank (AllocEntry.pushed w callDepth).mem secondRef 8 (Slot.va child 0) := by
  obtain ⟨_,down,entry⟩ := deep.trace
  rw [← down.mem] at desc
  exact ⟨desc.1,(callRoom.writes w).keep (entry.writes.keep desc.2 (by decide +kernel))
    (by decide +kernel)⟩

theorem Deeper.indirect [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (deep : Deeper b z w child) (p : Plan b)
    (obj : Check.Guard z.mem child cursorDepth (.large .second) (direct (offset (count b))))
    (node : Child b w.mem child) :
    owns (GF := GF) w.mem ⊢ ⌜AllocEntry.Indirect b w child callDepth entrySP secondRef 0 2⌝ := by
  obtain ⟨sp,arg,_,_,_,parent,pte,_⟩ := deep.fields
  have spills := callRoom.writes w
  have byte := Segment.subword (GF := GF) (i := 3) node.data
    (Slot.fieldNat (i := 3) (node.frame.paAligned p 0 (by decide)) (by decide)) (by decide)
  iintro Hm
  ihave %level := byte $$ Hm
  ipureintro
  exact ⟨sp,arg,callRoom,deep.space,node.frame,level,
    ⟨parent.1,spills.keep parent.2 (by decide +kernel)⟩,deep.descriptor obj.descriptor,
    ⟨pte.1,spills.keep pte.2 (by decide +kernel)⟩⟩

theorem Deeper.decidePath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (deep : Deeper b z w child) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (obj : Check.Guard z.mem child cursorDepth (.large .second) (direct (offset (count b))))
    (node : Child b w.mem child) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.entry
      (w.own cpu) AllocEntry.decisionRows AllocEntry.allocatePC ((secondTest w child).own cpu) := by
  intro elf ok
  unfold Binary.resumeAt State.own secondTest
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %input := deep.indirect (GF := GF) p obj node $$ Hm
  have path := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram input (by decide) rfl elf ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

end M0.Runtime.Kspace.Table.Boot.Linear
