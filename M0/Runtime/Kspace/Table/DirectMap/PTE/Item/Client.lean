import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Spec

/-! Neither the count update nor its single-byte return tag can
overlap the original argument. All fields of the request are read
again from their actual stack locations. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 600000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

theorem requestAfter (p : Plan b) (room : Cursor.Room d) (lower : 304 ≤ d)
    (frame : Slot.Frame b a) (request : Enter.Request s.mem d limit pa)
    (post : Count.Post b s t a (Setup.parent d + 8) n) : Enter.Request t.mem d limit pa := by
  have keep (i : Nat) {k : Nat} {x : BitVec (8*k)}
      (old : Read imageBank s.mem (Stack.addr d + BitVec.ofNat 64 i) k x)
      (lo : 208 ≤ i := by decide) (hi : i+k ≤ 224 := by decide) :
      Read imageBank t.mem (Stack.addr d + BitVec.ofNat 64 i) k x := by
    have := room.upper
    have pos := (byte (d + i) (by omega)).2.2
    rw [← Stack.plus] at pos
    refine ⟨old.1,post.stack p frame old.2 (.inl ?_) ?_⟩
    · rw [Count.resultAt room lower,pos]
      unfold Replace.depth
      omega
    rw [pos]
    omega
  exact ⟨keep 208 request.present,keep 209 request.level,keep 210 request.flags,
    keep 212 request.kind,keep 216 request.address⟩

theorem fromCount {i : Nat} (p : Plan b) (room : Cursor.Room d) (frame : Slot.Frame b a)
    (request : Enter.Request s.mem d limit pa) (setup : Setup.Post s u a d limit old i)
    (counted : Count.Post b u t a (Setup.parent d + 8) n) :
    Ready t d limit pa :=
  ⟨⟨room,setup.lower⟩,(counted.keeps 2 (by decide)).trans setup.stack,
    (counted.keeps 12 (by decide)).trans setup.item,(counted.keeps 11 (by decide)).trans setup.present,
    (counted.keeps 13 (by decide)).trans setup.tag,(counted.keeps 14 (by decide)).trans setup.kind,
    counted.space setup.space,requestAfter p room setup.lower frame (setup.request room request) counted⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
