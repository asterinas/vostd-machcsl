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

structure ReadyNext (b : BootConfig) (s z : State) (a word : PAddr) : Prop where
  gp : z.regs.get 3 = KA.cpuLocal
  isa : DirectMap.PTE.Encode.ISA z.mem word
  unlocked : Report.Word z.mem (Unlock.flag b (a+4096)) 1 0
  parent : Report.Word z.mem (Slot.pa b a 0) 2 256
  child : Report.Word z.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b))
  bounds : Track.Published (Track.region b) z.mem
  trace : ∃ u, Cleaned b s u a word ∧ DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b)

theorem Cleaned.next (out : Cleaned b t u a word) (p : Plan b)
    (post : DirectMap.Next.Post u z cursorDepth (FrameMeta.trackedStart b)) :
    ReadyNext b t z a word := by
  have low := cursorRoom.geometry.2.2
  have high : (Cursor.lo cursorDepth).toNat + 16 ≤ Input.Tail.apPA.toNat :=
    Nat.le_trans low (by decide +kernel)
  exact ⟨(post.keeps 3 (by decide)).trans out.gp,out.isa.stack post.writes low,
    post.writes.keep out.unlocked (.inl (Nat.le_trans high (Unlock.flag_high out.frame p))),
    post.writes.keep out.parent (.inl (Nat.le_trans high (out.root.afterDataAt p 0 (by decide)))),
    post.writes.keep out.child (.inl (Nat.le_trans high (out.frame.afterDataAt p 0 (by decide)))),
    ⟨post.writes.keep out.bounds.beginAt (.inl (Nat.le_trans low (by decide +kernel))),
     post.writes.keep out.bounds.endAt (.inl (Nat.le_trans low (by decide +kernel)))⟩,u,out,post⟩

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

theorem ReadyNext.fields (out : ReadyNext b s z a word) (p : Plan b) :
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
    Report.Word z.mem (Cursor.hi cursorDepth) 8 (base + bytes) ∧ Walk.StackSpace z.mem := by
  obtain ⟨u,clean,post⟩ := out.trace
  have size : DirectMap.Next.length u.regs = DirectMap.Next.length s.regs := by
    rw [DirectMap.Next.length,clean.keeps 18 (by decide),clean.keeps 9 (by decide)]
    rfl
  dsimp only
  rw [← descriptorBase p,← size]
  exact ⟨post.stack,post.result,post.table,post.token,post.source,post.interval,post.level,
    post.ra,post.beginAt,post.size,post.first,post.last,post.space⟩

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
  exact ⟨z,path.append (body.frame _),out.next p post⟩

end M0.Runtime.Kspace.Table.Boot.Linear
