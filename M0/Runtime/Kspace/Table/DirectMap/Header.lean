import M0.Runtime.Kspace.Table.DirectMap.Prepare
import M0.Runtime.WordCopy.Stack

/-! The ten words copied by memcpy are immediately above the
caller’s four saved words. None of the five subsequent stores
overlaps that tail. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

theorem payload {r : State} {c : Cursor.Copy.Call}
    (room : Cursor.Room d) (stage : Cursor.Copy.PostAt c r s d v w x y)
    (copied : WordCopy.Post s t (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    Read imageBank t.mem (Stack.addr d + 160) 8 w ∧
    Read imageBank t.mem (Stack.addr d + 168) 8 x ∧
    Read imageBank t.mem (Stack.addr d + 176) 8 y := by
  have last : (physical (Stack.addr d + 80)).toNat = initStackPA.toNat + (d + 80) := (room.slot 80).2
  have edits : Writes s.mem t.mem (physical (Stack.addr d + 80)) 80 := copied.writes
  refine ⟨⟨stage.first.1,edits.keep stage.first.2 ?_⟩,
    ⟨stage.second.1,edits.keep stage.second.2 ?_⟩,⟨stage.third.1,edits.keep stage.third.2 ?_⟩⟩
  · exact .inl (by rw [last]; have pos : (physical (Stack.addr d + 160)).toNat = initStackPA.toNat + (d+160) := (room.slot 160).2; omega)
  · have pos : (physical (Stack.addr d + 168)).toNat = initStackPA.toNat + (d+168) := (room.slot 168).2
    exact .inl (by omega)
  have pos : (physical (Stack.addr d + 176)).toNat = initStackPA.toNat + (d+176) := (room.slot 176).2
  exact .inl (by omega)

theorem fromCopy {r : State} (range : Cursor.Range limit)
    (room : Cursor.Room d) (size : s.regs.get 19 = limit) (endReg : s.regs.get 21 = direct limit)
    (stage : Cursor.Copy.Post r s d v w x y)
    (copied : WordCopy.Post s t (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    Ready t d limit v w x y := by
  obtain ⟨first,second,third⟩ := payload room stage copied
  exact ⟨room,range,copied.stack.trans stage.stack,copied.stackSpace stage.space,
    (copied.keeps 19 (by decide)).trans size,(copied.keeps 21 (by decide)).trans endReg,
    (copied.keeps 20 (by decide)).trans stage.tag,first,second,third⟩

theorem putHeader (room : Cursor.Room d) (store : CanStore s.mem (header d v w x y))
    (zero : Writes (install s.mem (header d v w x y)) t.mem (physical (Stack.addr d + 208)) 8) :
    Writes s.mem (install s.mem (header d v w x y)) (physical (Stack.addr d + 48)) 32 ∧
    Initialized s t d v w x y := by
  let m := install s.mem (header d v w x y)
  have edits : Writes s.mem m (physical (Stack.addr d + 48)) 32 :=
    StackStores.footprint _ _ _ _ (area room).bounds
  have sep : ((header d v w x y).map Prod.fst).Pairwise Borrow.disjoint := (area room).apart
  have last : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) := (room.slot 208).2
  have keep {a z} (i : Nat) (al : i%8=0) (hi : i+8 ≤ 208)
      (addr : a = Stack.addr d + BitVec.ofNat 64 i)
      (read : Read imageBank m a 8 z) :
      Read imageBank t.mem a 8 z := by
    refine ⟨read.1,zero.keep read.2 (.inr ?_)⟩
    rw [addr,(room.slot i al (by omega)).2,last]
    omega
  exact ⟨edits,
    keep 48 (by decide) (by decide) rfl (StackStores.read store sep 0 _ _),
    keep 56 (by decide) (by decide) rfl (StackStores.read store sep 1 _ _),
    keep 64 (by decide) (by decide) rfl (StackStores.read store sep 2 _ _),
    keep 72 (by decide) (by decide) rfl (StackStores.read store sep 3 _ _),m,edits,zero⟩

theorem prepared (h : Ready s d limit v w x y) :
    Begin (started (staged s d v w x y)) d limit ∧
    Initialized s (started (staged s d v w x y)) d v w x y := by
  have zero := Writes.store (install s.mem (header d v w x y)) (physical (Stack.addr d + 208)) 8 0
  obtain ⟨edits,out⟩ := putHeader (t := started (staged s d v w x y)) h.room h.store zero
  exact ⟨⟨h.stack,fun ok => zero.has (edits.has (h.space ok)),h.size,rfl,rfl,rfl,rfl,rfl,rfl⟩,out⟩

end M0.Runtime.Kspace.Table.DirectMap
