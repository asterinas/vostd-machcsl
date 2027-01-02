import M0.Runtime.Kspace.Table.Boot.Linear.Drop
import M0.Runtime.Kspace.Table.DirectMap.Release.Proof

/-! On an aligned exit the rounded guard interval is exactly the
installed prefix. Both encodings of the A/D policy are leaf entries. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open DirectMap

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

theorem releaseBounds (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false) :
    (Cursor.Dfs.slice b.limit).first = 0 ∧ (Cursor.Dfs.slice b.limit).stop =
      count b + if b.limit.toNat % 2^30 = 0 then 0 else 1 := by
  refine ⟨by rw [Cursor.Dfs.sliceFirst,small]; rfl,?_⟩
  rw [Cursor.Dfs.Start.Slice.stop,Cursor.Dfs.Start.Slice.full,Cursor.Dfs.Start.Slice.extra,
    Cursor.Dfs.offset base,small]
  simp only [Cursor.Dfs.slice,small,Bool.false_eq_true,ite_false,Nat.zero_add]
  rfl

theorem flagsLeaf {pte : PAddr} (word : PAddr)
    (bits : pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27) :
    Release.Scan.Leaf pte := by
  have mask (x : PAddr) (ok : 1023 &&& x = x) : (pte &&& x) =
      ((if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27 : PAddr) &&& x) := by
    rw [←bits,BitVec.and_assoc,ok]
  unfold Release.Scan.Leaf
  rw [mask 1 (by decide),mask 14 (by decide)]
  split <;> decide

theorem leaves (word : PAddr) (small : Cursor.wide b.limit = false) :
    Release.Scan.Leaves (table word (count b)) (count b) :=
  fun _ hi => flagsLeaf word (leaf word small hi).2

theorem Dropped.ready (h : Dropped b s a word) (base : Cursor.Range b.limit)
    (small : Cursor.wide b.limit = false) (zero : b.limit.toNat % 2^30 = 0) :
    Release.Ready b s (a+4096) cursorDepth (Cursor.Dfs.slice b.limit) (table word (count b)) := by
  refine ⟨Release.Enter.fromDrop h.args h.held cursorRoom (by decide +kernel) base,h.region,?_,?_⟩
  · obtain ⟨_,_,locked⟩ := h.held.locked
    exact Segment.narrow ⟨_,locked⟩ (by decide)
  intro i _ hi
  rw [(releaseBounds base small).2,ite_eq_left zero,Nat.add_zero] at hi
  exact leaves word small i hi

structure Released (b : BootConfig) (t : State) (a word : PAddr) : Prop where
  root : Slot.Frame b a
  frame : Slot.Frame b (a+4096)
  region : Memset.Region b.ram (a+4096) 4096
  unlocked : Report.Word t.mem (Unlock.flag b (a+4096)) 1 0
  parent : Report.Word t.mem (Slot.pa b a 0) 2 256
  child : Report.Word t.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b))
  isa : PTE.Encode.ISA t.mem word b.harts
  stack : t.regs.get 2 = Stack.addr cursorDepth
  link : t.regs.get 1 = Drop.returnPC
  space : Walk.StackSpace t.mem
  empty : ∀ i < 4, PadIntegral.Read imageBank t.mem (Drop.tag cursorDepth i) 8 0

theorem Dropped.released (h : Dropped b s a word) (p : Plan b)
    (post : Release.Post b s t (a+4096) cursorDepth (Cursor.Dfs.slice b.limit)) :
    Released b t a word := by
  obtain ⟨_,push,unlock⟩ := post.writes
  have room : Release.Enter.Room cursorDepth :=
    ⟨cursorRoom.aligned,by decide +kernel,by decide +kernel⟩
  have after {q} (frame : Slot.Frame b q) :=
    Nat.le_trans room.below (Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide)))
  have diff : a+4096 ≠ a := fun e =>
    (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp e)
  have separate := Table.Loop.released p h.root h.held.frame diff
  have addr := Unlock.flag_nat h.held.frame p
  have high := Unlock.flag_high h.held.frame p
  refine ⟨h.root,h.held.frame,h.region,post.unlocked,
    unlock.keep (push.keep h.parent (.inl (after h.root))) ?_,
    unlock.keep (push.keep h.child (.inl (after h.held.frame))) ?_,
    (h.isa.stack push (by decide +kernel)).release p h.held.frame unlock,
    (post.restored.regs 2 (by decide)).trans h.args.stack,
    (post.restored.regs 1 (by decide)).trans h.args.link,
    fun ok => unlock.has (push.has (h.args.space ok)),?_⟩
  · unfold apart at separate ⊢
    omega
  · exact .inr (by omega)
  intro i hi
  have pos := Drop.tagPosition cursorRoom hi
  have first := room.beginAt
  have last : initStackPA.toNat + (cursorDepth + (48 + 16 * i)) + 8 ≤ Input.Tail.apPA.toNat := by
    have bound : initStackPA.toNat + (cursorDepth + 96) + 8 ≤ Input.Tail.apPA.toNat := by decide +kernel
    omega
  have read := h.args.empty i hi
  exact ⟨read.1,unlock.keep (push.keep read.2 (.inl (by omega))) (.inr (by omega))⟩

end M0.Runtime.Kspace.Table.Boot.Linear
