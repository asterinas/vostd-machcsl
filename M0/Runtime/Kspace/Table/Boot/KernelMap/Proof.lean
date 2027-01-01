import M0.Runtime.Kspace.Table.Boot.KernelMap.Spec

/-! The interval update leaves the root reference at the bottom
of the frame. Its endpoints select root slot 511 and child slot 510. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}

theorem _root_.M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Called.root
    (h : Called s t) (old : Word s.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0)) :
    Word t.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0) :=
  h.writes.keep old (by decide +kernel)

theorem request (h : Called s t)
    (root : Word t.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0))
    (aligned : a.toNat % 4096 = 0) : Request t a := by
  have lo := h.first
  have hi := h.last
  rw [DescriptorMap.Regions.linkedRange.1] at lo hi
  exact ⟨⟨⟨cursorRoom,by decide +kernel⟩,h.space,h.stack,h.source,h.token,
    (DescriptorMap.Regions.kernelLevel h).2.2,h.interval,lo,hi,.inl rfl,
    by decide +kernel,by decide +kernel,by decide +kernel⟩,h.result,h.table,root,aligned⟩

theorem shared (out : Lookup t u a) : Cursor.Find.Shared u a 511 false := by
  refine ⟨out.top,?_,?_,out.base,out.mask,out.table,out.empty,by decide,?_,?_⟩
  · rw [out.order]; rfl
  · rw [out.order]; rfl
  · rw [out.start]; decide +kernel
  rw [out.last]; decide +kernel

theorem childReady (out : Lookup t u a) :
    Cursor.Child.Ready (Cursor.Find.found u a child 511 f) child KA.kernelBase stop := by
  have keep := Cursor.Find.kept u a child 511 f
  exact ⟨rfl,(keep 19 (by decide)).trans out.start,(keep 24 (by decide)).trans out.last,
    (keep 20 (by decide)).trans out.top,rfl,(keep 26 (by decide)).trans out.base⟩

theorem slots : Cursor.Child.descend false KA.kernelBase stop = true ∧
    Cursor.Child.slot KA.kernelBase = 510 := by decide +kernel

theorem Probed.writes (h : Probed t z a child f) :
    Writes t.mem z.mem (Cursor.New.fromPA cursorDepth) 240 := by
  obtain ⟨_,lookup,out⟩ := h.trace
  rw [out.mem]
  exact lookup.writes

theorem Probed.args (h : Probed t z a child f) :
    Cursor.New.FrameArgs z.mem cursorDepth DescriptorMap.Regions.location stop := by
  obtain ⟨u,lookup,out⟩ := h.trace
  have space : Walk.StackSpace (Cursor.New.pushed t cursorDepth).mem :=
    fun ok => (Cursor.New.pushEdits h.request.toCheckArgs).has (h.request.space ok)
  rw [out.mem]
  change Cursor.New.FrameArgs u.mem _ _ _
  rw [lookup.image]
  exact h.request.layout.arguments _ _ space

theorem Probed.saved (h : Probed t z a child f) :
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp cursorDepth) t.regs z.mem := by
  obtain ⟨_,lookup,out⟩ := h.trace
  rw [out.mem]
  exact lookup.saved

theorem Probed.gp (h : Probed t z a child f) : z.regs.get 3 = t.regs.get 3 := by
  obtain ⟨u,lookup,out⟩ := h.trace
  exact (out.kept 3 (by decide)).trans ((Cursor.Find.kept u a child 511 f 3
    (by decide)).trans (lookup.keeps 3 (by decide)))

theorem Probed.missing (h : Probed t z a child f) :
    z.regs.get 9 = child ∧ z.regs.get 18 = 510 ∧ z.regs.get 27 = 2 := by
  obtain ⟨_,_,out⟩ := h.trace
  obtain ⟨slot,level⟩ := out.missing rfl
  rw [slots.2] at slot
  exact ⟨out.kept 9 (by decide),slot,level⟩

theorem Probed.prepare (h : Probed t z a child f) (small : Cursor.wide b.limit = false)
    (node : Cursor.Node b z.mem child 3) :
    ∃ y, Cursor.Lock.ReadyAt b z child b.limit y cursorDepth
      DescriptorMap.Regions.location KA.kernelBase stop := by
  rw [show (3 : BitVec 8) = Cursor.Lock.byteLevel b.limit by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]; rfl] at node
  obtain ⟨y,cell⟩ := Cursor.Lock.Cell.ofNode node
  obtain ⟨u,lookup,out⟩ := h.trace
  have keep := Cursor.Find.kept u a child 511 f
  refine ⟨y,cell,(out.kept 2 (by decide)).trans ((keep 2 (by decide)).trans lookup.stack),
    h.missing.1,(out.kept 19 (by decide)).trans ((keep 19 (by decide)).trans lookup.start),
    (out.kept 25 (by decide)).trans ((keep 25 (by decide)).trans lookup.bias),
    cursorRoom,by decide +kernel,?_,h.args⟩
  rw [out.mem]
  exact lookup.space

end M0.Runtime.Kspace.Table.Boot.KernelMap
