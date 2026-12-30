import M0.Runtime.Kspace.Table.DirectMap.Replace.Proof
import M0.Runtime.Kspace.Table.Cursor.Lock.Held
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout

/-! The caller still owns the same cursor, lock and mapping item
after this call setup. The saved parent frame starts exactly where
the callee's last spilled register ends. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n i : Nat} {a limit pte va : PAddr} {m : Memory}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

variable (out : Post s t a d limit pte va i)
include out

theorem Post.upper (room : Cursor.Room d) :
    (physical (Stack.addr (depth d) + 24)).toNat + 72 =
      initStackPA.toNat + (d-160) := by
  have pos : (physical (Stack.addr (depth d) + 24)).toNat =
      initStackPA.toNat + (depth d + 24) := (Pass.area (layout room out.lower)).start
  have upper : initStackPA.toNat + (depth d + 24) + 72 = initStackPA.toNat + (d-160) := by
    have := out.lower
    unfold depth
    omega
  exact (congrArg (· + 72) pos).trans upper

theorem Post.keep (room : Cursor.Room d) {q : PAddr} {x : BitVec (8*n)}
    (word : Word s.mem q n x) (high : initStackPA.toNat + (d-160) ≤ q.toNat) :
    Word t.mem q n x :=
  out.writes.keep word (.inl (Nat.le_trans (Nat.le_of_eq (out.upper room)) high))

theorem Post.held {b : BootConfig} (p : Plan b) (room : Cursor.Room d)
    (h : Cursor.Lock.Held b s.mem a limit) : Cursor.Lock.Held b t.mem a limit := by
  apply h.keep p out.writes
  rw [out.upper room]
  have := room.upper
  omega

theorem Post.request {pa : PAddr} (room : Cursor.Room d) (h : Enter.Request s.mem d limit pa) :
    Enter.Request t.mem d limit pa := by
  have keep (off : Nat) {n : Nat} {x : BitVec (8*n)}
      (w : PadIntegral.Read imageBank s.mem (Stack.addr d + BitVec.ofNat 64 off) n x)
      (small : off ≤ 216 := by decide) :
      PadIntegral.Read imageBank t.mem (Stack.addr d + BitVec.ofNat 64 off) n x := by
    have := room.upper
    have pos := (byte (d+off) (by omega)).2.2
    rw [← Stack.plus] at pos
    exact ⟨w.1,out.keep room w.2 (by rw [pos]; omega)⟩
  exact ⟨keep 208 h.present,keep 209 h.level,keep 210 h.flags,keep 212 h.kind,keep 216 h.address⟩

end M0.Runtime.Kspace.Table.DirectMap.Replace
