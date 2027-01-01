import M0.Runtime.Kspace.Table.Boot.Linear.TailCursor

/-! Return from Entry::replace, restore the mapping loop's register
frame, and move to another slot of the active lower-level table. The
descriptor count, target address and slot index are independent. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {src pre w y t : State} {a pa word : PAddr} {r : FreeRAM}
    {i : Nat} {n : BitVec 16}

theorem back [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b)
    (cursor : TailCursor b w.mem r a pa) (frame : Slot.Frame b (tailFrame b r a))
    (saved : DirectMap.Enter.Saved cursorDepth src.regs w.mem)
    (stack : src.regs.get 2 = Stack.addr cursorDepth) (ra : src.regs.get 1 = DirectMap.returnPC)
    (call : SlotBranch pre w) (visit : SlotVisit w y (tailPage b) pa i)
    (out : Install.Insert.Post b y t (tailFrame b r a) (tailPage b) pa word i n)
    (align : (direct pa).toNat % (tailPage b).width = 0)
    (inside : Forward.Inside.index (tailPage b) (direct pa) ≠ 0) :
    ∃ z : State, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) moveRows DirectMap.returnPC
      (z.own cpu) ∧ TailCursor b z.mem r a (pa + (tailPage b).word) ∧ Walk.StackSpace z.mem ∧
      z.regs.get 2 = Stack.addr cursorDepth ∧
      (∀ k ∈ DirectMap.Enter.slots.map Prod.fst, z.regs.get k = src.regs.get k) ∧
      z.regs.get 3 = w.regs.get 3 ∧
      Writes t.mem z.mem initStackPA initStackSize := by
  obtain ⟨v,ret,j,done,tail,ready,space⟩ := exitAt (g := .large .third) (src := src) cpu hc image access p frame
    saved stack cursor.fields.level cursor.fields.current cursor.fields.start call visit out
  obtain ⟨z,forward,moved⟩ := moveInside (b := b) cpu hc image access (tail.ra.trans ra) ready inside
  obtain ⟨kept,room⟩ := insideFields (src := src) tail moved space
  have restored : TailCursor b j.mem r a pa := by
    apply cursor.keep
    intro q sz val old low high
    exact done.aboveAt p frame visit out old (Nat.le_trans (by decide +kernel) low)
      (Nat.le_trans high (by decide +kernel))
  have nextCursor : TailCursor b z.mem r a (pa + (tailPage b).word) :=
    restored.afterInside moved tail.mem (Install.advanceAlignedAt align)
  refine ⟨z,ret.append forward,nextCursor,room,moved.stack,kept,
    (moved.keeps 3 (by decide)).trans (done.gp visit out tail),?_⟩
  obtain ⟨_,spill,update⟩ := moved.edits
  rw [tail.mem] at spill
  exact ((done.writes.widen (by decide +kernel) (by decide +kernel)).trans
    (spill.widen (by decide +kernel) (by decide +kernel))).trans
    (update.widen (by decide +kernel) (by decide +kernel))

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
