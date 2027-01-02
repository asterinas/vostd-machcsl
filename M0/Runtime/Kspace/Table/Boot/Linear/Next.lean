import M0.Runtime.Kspace.Table.Boot.Linear.Empty
import M0.Runtime.Kspace.Table.DirectMap.Next.Link
import M0.Runtime.Metadata.Mark.Geometry

/-! The next cursor spans frame descriptors. Its length comes from the
saved pair of caller registers. No alignment or ordering of this pair
is required to reach the call. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

variable {b : BootConfig} {s t u z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def nextRows := emptyRows ++ DirectMap.Next.rows

theorem savedLength (h : DirectMap.savedBounds t = DirectMap.savedBounds s) :
    DirectMap.Next.length t.regs = DirectMap.Next.length s.regs :=
  congrArg (fun pair => pair.2.1 - pair.1) h

/-- An unlock is harmless even when the flag already reads zero. -/
theorem IdleChild.unlock {m n : Memory} {addr c : PAddr} (h : IdleChild b m c)
    (p : Plan b) (frame : Slot.Frame b addr) (write : Writes m n (Unlock.flag b addr) 1)
    (clear : Report.Word n (Unlock.flag b addr) 1 0) : IdleChild b n c := by
  have pos := Unlock.flag_nat frame p
  by_cases eq : c = addr
  · subst addr
    exact ⟨h.frame,write.keep h.data (.inr (by omega)),write.has h.space,clear,h.mapped⟩
  exact h.descriptor p frame eq write (by omega) (by omega)

/-- The descriptor cursor call receives the same register and stack
arguments after either kind of release. Only the occupied child count
differs between a whole-GiB prefix and a nonempty suffix. -/
structure DescriptorCall (b : BootConfig) (s z : State) (a word : PAddr) (n : Nat) : Prop where
  root : Report.Word z.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0)
  gp : z.regs.get 3 = KA.cpuLocal
  isa : DirectMap.PTE.Encode.ISA z.mem word b.harts
  unlocked : Report.Word z.mem (Unlock.flag b (a+4096)) 1 0
  parent : Report.Word z.mem (Slot.pa b a 0) 2 256
  child : Report.Word z.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 n)
  bounds : Track.Published (Track.region b) z.mem
  empty : ∀ i < 4, PadIntegral.Read imageBank z.mem (DirectMap.Drop.tag cursorDepth i) 8 0
  siblings : PreservesSiblings b s.mem z.mem a
  setup : ∃ u, DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b) ∧
    DirectMap.savedBounds u = DirectMap.savedBounds s

theorem DescriptorCall.ofPost {n : Nat} (p : Plan b)
    (root : Slot.Frame b a) (frame : Slot.Frame b (a+4096))
    (post : DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b))
    (slot : RootSlot u.mem a)
    (gp : u.regs.get 3 = KA.cpuLocal) (isa : DirectMap.PTE.Encode.ISA u.mem word b.harts)
    (unlocked : Report.Word u.mem (Unlock.flag b (a+4096)) 1 0)
    (parent : Report.Word u.mem (Slot.pa b a 0) 2 256)
    (child : Report.Word u.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 n))
    (bounds : Track.Published (Track.region b) u.mem)
    (empty : ∀ i < 4, PadIntegral.Read imageBank u.mem (DirectMap.Drop.tag cursorDepth i) 8 0)
    (siblings : PreservesSiblings b s.mem u.mem a)
    (saved : DirectMap.savedBounds u = DirectMap.savedBounds s) :
    DescriptorCall b s z a word n := by
  have low := cursorRoom.geometry.2.2
  have high : (Cursor.lo cursorDepth).toNat + 16 ≤ Input.Tail.apPA.toNat :=
    Nat.le_trans low (by decide +kernel)
  refine ⟨slot.after post.writes,(post.keeps 3 (by decide)).trans gp,isa.stack post.writes (by decide +kernel),
    post.writes.keep unlocked (.inl (Nat.le_trans high (Unlock.flag_high frame p))),
    post.writes.keep parent (.inl (Nat.le_trans high (root.afterDataAt p 0 (by decide)))),
    post.writes.keep child (.inl (Nat.le_trans high (frame.afterDataAt p 0 (by decide)))),
    ⟨post.writes.keep bounds.beginAt (.inl (Nat.le_trans low (by decide +kernel))),
     post.writes.keep bounds.endAt (.inl (Nat.le_trans low (by decide +kernel)))⟩,?_,
    (fun diff node => (siblings diff node).below p post.writes high),u,post,saved⟩
  intro i hi
  have read := empty i hi
  refine ⟨read.1,post.writes.keep read.2 (.inl ?_)⟩
  rw [DirectMap.Drop.tagPosition cursorRoom hi]
  exact Nat.le_trans (by decide +kernel : (Cursor.lo cursorDepth).toNat + 16 ≤
    initStackPA.toNat + (cursorDepth+48)) (by omega)

structure ReadyNext (b : BootConfig) (s z : State) (a word : PAddr) : Prop
    extends DescriptorCall b s z a word (count b) where
  trace : ∃ u, Cleaned b s u a word ∧ DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b)

theorem RootSlot.afterTag {m n : Memory} {i : Nat} (slot : RootSlot m a)
    (edit : Writes m n (physical (DirectMap.Drop.tag cursorDepth i)) 8) (hi : i < 4) :
    RootSlot n a := by
  refine slot.after edit (.inr ?_)
  rw [DirectMap.Drop.tagPosition cursorRoom hi,cursorRoom.base.2]
  omega

theorem Cleaned.rootSlot (out : Cleaned b t u a word) (p : Plan b)
    (slot : RootSlot t.mem a) : RootSlot u.mem a := by
  obtain ⟨_,returned,test⟩ := out.trace
  obtain ⟨_,drop,_,back⟩ := returned.trace
  obtain ⟨_,spill,tag⟩ := drop.edits
  obtain ⟨_,push,unlock⟩ := back.writes
  have cleared := (slot.after spill).afterTag tag (DirectMap.Drop.selectedBound _).2
  rw [test.mem]
  exact (cleared.after push).after unlock
    (.inr (Nat.le_trans (by decide +kernel) (Unlock.flag_high out.frame p)))

theorem Cleaned.next (out : Cleaned b t u a word) (p : Plan b) (slot : RootSlot t.mem a)
    (post : DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b)) :
    ReadyNext b t z a word := by
  have saved : DirectMap.savedBounds u = DirectMap.savedBounds t :=
    Prod.ext (out.keeps 9 (by decide)) (Prod.ext (out.keeps 18 (by decide)) (out.keeps 8 (by decide)))
  have siblings : PreservesSiblings b t.mem u.mem a := by
    obtain ⟨_,returned,test⟩ := out.trace
    obtain ⟨_,drop,_,back⟩ := returned.trace
    obtain ⟨_,push,unlock⟩ := back.writes
    rw [test.mem]
    intro c _ node
    exact ((node.below p drop.writes).below p push).unlock p out.frame unlock back.unlocked
  exact ⟨DescriptorCall.ofPost p out.root out.frame post (out.rootSlot p slot) out.gp out.isa out.unlocked
    out.parent out.child out.bounds out.empty siblings saved,u,out,post⟩

theorem descriptorBase (p : Plan b) :
    DirectMap.Next.base (FrameMeta.trackedStart b) = Slot.va (FrameMeta.trackedStart b) 0 := by
  have aligned := (FrameMeta.trackedBounds b.ram).2.2
  rw [← Mark.tracked p] at aligned
  have shift (a : PAddr) (ha : a.toNat % 0x40000 = 0) :
      (a >>> 12) <<< 6 = a >>> 6 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  rw [DirectMap.Next.base,shift _ aligned,Slot.va]
  exact (BitVec.add_zero _).symm

abbrev DescriptorFields (b : BootConfig) (s z : State) : Prop :=
    let base := Slot.va (FrameMeta.trackedStart b) 0
    let bytes := DirectMap.Next.length s.regs
    z.regs.get 2 = Stack.addr cursorDepth ∧
    z.regs.get 10 = Stack.addr cursorDepth + 208 ∧
    z.regs.get 11 = Stack.addr cursorDepth ∧
    z.regs.get 12 = Stack.addr cursorDepth + 327 ∧
    z.regs.get 13 = DirectMap.Next.location ∧
    z.regs.get 14 = Stack.addr cursorDepth + 32 ∧
    z.regs.get 15 = DirectMap.Next.order (DirectMap.Next.covered base bytes) ∧
    z.regs.get 1 = DirectMap.Next.returnPC ∧
    z.regs.get 19 = base ∧ z.regs.get 20 = bytes ∧
    Report.Word z.mem (Cursor.lo cursorDepth) 8 base ∧
    Report.Word z.mem (Cursor.hi cursorDepth) 8 (base + bytes) ∧ Walk.StackSpace z.mem

theorem DescriptorCall.fields {n : Nat} (out : DescriptorCall b s z a word n)
    (p : Plan b) : DescriptorFields b s z := by
  obtain ⟨_,post,saved⟩ := out.setup
  unfold DescriptorFields
  dsimp only
  rw [← descriptorBase p,← savedLength saved]
  exact ⟨post.stack,post.result,post.table,post.token,post.source,post.interval,post.level,
    post.ra,post.beginAt,post.size,post.first,post.last,post.space⟩

theorem ReadyNext.fields (out : ReadyNext b s z a word) (p : Plan b) : DescriptorFields b s z :=
  out.toDescriptorCall.fields p

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toNext (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (zero : b.limit.toNat % 2^30 = 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Loop.finishedPC
      iprop(t.own cpu ∗ pages b real r a word) nextRows DirectMap.Next.exitPC
      iprop(z.own cpu ∗ pages b real r a word) ∧ ReadyNext b t z a word := by
  obtain ⟨u,path,out⟩ := toEmpty (rsw := rsw) (real := real) cpu hc image p cov ram h small zero
  obtain ⟨z,body,post⟩ := DirectMap.Next.run (d := cursorDepth) (s := u)
    (start := FrameMeta.trackedStart b) cpu hc image (Tree.access cpu hc b rsw)
    ⟨cursorRoom,out.stack,out.space,out.bounds.beginAt⟩
  exact ⟨z,path.append (body.frame _),out.next p h.live.rootSlot post⟩

end M0.Runtime.Kspace.Table.Boot.Linear
