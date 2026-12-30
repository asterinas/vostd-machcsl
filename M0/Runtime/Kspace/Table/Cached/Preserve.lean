import M0.Runtime.Kspace.Table.Cached.Spec
import M0.Runtime.Kspace.Table.Loop.ISA
import M0.Runtime.Kspace.Table.AllocEntry.Success.Effect

/-! Transport the initialized cache and read-only constants through
the temporary stack slots and the descriptor writes. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
variable {inv : Inventory}

theorem Ready.stack (h : Ready img b inv m) (p : Plan b)
    {q : PAddr} {k} (w : Writes m n q k) (low : q.toNat + k ≤ initRoPA.toNat) :
    Ready img b inv n :=
  ⟨h.pages.stack p w low,(fun {_ _} ok => Boot.constantsAfter h.ro w (.inl low) ok),
    h.cell.imp fun _ cell => cell.stack w low⟩

theorem Ready.descriptor (h : Ready img b inv m) (p : Plan b)
    (frame : Slot.Frame b a) (away : a ∉ inv.pending)
    {q : PAddr} {k} (w : Writes m n q k) (lo : (Slot.pa b a 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b a 0).toNat + 64) : Ready img b inv n := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  refine ⟨h.pages.descriptor p frame ?_ w lo hi,(fun {_ _} ok =>
    Boot.constantsAfter h.ro w (.inr (Nat.le_trans (by decide +kernel) high)) ok),
    h.cell.imp fun _ cell => ⟨w.keep cell.armed (.inr (Nat.le_trans (by decide +kernel) high)),
      w.keep cell.mask (.inr (Nat.le_trans (by decide +kernel) high))⟩⟩
  simpa only [List.mem_reverse] using away

theorem Acquired.release (h : Acquired img b inv a m) (p : Plan b)
    (writes : Writes m n (Unlock.flag b a) 1) : Ready img b inv n := by
  have eq : (Unlock.flag b a).toNat = (Slot.pa b a 0).toNat + 4 := Claim.flagPos p h.frame
  exact h.toReady.descriptor p h.frame h.fresh writes (by omega) (by omega)

theorem acquired (h : Ready img b inv m) (p : Plan b)
    (room : AllocEntry.Room d) (low : 48 ≤ d) (parent : Slot.Frame b root)
    (child : Slot.Frame b a) (unused : a ∉ inv.pending) (other : root ∉ inv.pending)
    (effect : AllocEntry.Success.Effect b root a d m n) : Acquired img b inv a n := by
  refine ⟨effect.preserve p room (by omega) parent child h
    (fun prior write lo => prior.stack p write lo) ?_,child,unused⟩
  intro m t z q k prior frame same write lo hi
  apply prior.descriptor p frame _ write lo hi
  rcases same with rfl | rfl
  · exact other
  exact unused

end M0.Runtime.Kspace.Table.Cached
