import M0.Runtime.Kspace.Pool.LocalInsert.Link
import M0.Runtime.Kspace.Pool.Local.Boot
import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout

/-! Bind insertion to the transfer caller at any aligned depth. The
caller keeps all stack words above its own SP, all shared data away
from the table and ID counter, and any remaining free descriptors. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion (Released)
open FrameAllocator.Lists (Model)
open Report (Word)
open Local (primary)

set_option maxHeartbeats 1650000

variable {b : BootConfig} {s t : State} {base sp lo : PAddr} {k d : Nat} {g l : Model}

theorem fromArgs (args : Transfer.Args s primary lo (Stack.addr d) k)
    (small : k < 18) (low : 192 ≤ d) (high : d ≤ initStackSize) (al : d % 8 = 0)
    (aligned : lo.toNat % Buddy.chunkBytes k = 0) (frame : Slot.Frame b lo)
    (released : Released b s.mem lo) (stored : Local.Stored b s.mem primary g l)
    (pub : Track.Published (Track.region b) s.mem) (space : Walk.StackSpace s.mem)
    (away : k ≠ 17 → Buddy.buddyAddr lo k ∉ l.heads k)
    (room : l.tag k = 0 → l.source.toNat < 2^63-1) :
    Ready b s primary (Stack.addr (d-192)) lo k g l :=
  ⟨by rw [args.stack]; exact Stack.minus low,args.fromPool,args.intoPool,args.order,
    small,aligned,frame,released,stored,pub,space,
    Transfer.Global.insertionLayout (d-192) (by omega) (by omega),
    Local.table,by decide +kernel,by decide +kernel,away,room⟩

theorem fromEmpty (args : Transfer.Args s primary lo (Stack.addr d) k)
    (small : k < 18) (low : 192 ≤ d) (high : d ≤ initStackSize) (al : d % 8 = 0)
    (aligned : lo.toNat % Buddy.chunkBytes k = 0) (frame : Slot.Frame b lo)
    (released : Released b s.mem lo) (stored : Stock.Stored b s.mem g)
    (empty : Cache.LocalEmpty s.mem)
    (pub : Track.Published (Track.region b) s.mem) (space : Walk.StackSpace s.mem)
    (room : g.source.toNat < 2^63-1) :
    Ready b s primary (Stack.addr (d-192)) lo k g (Local.empty g.source) :=
  fromArgs args small low high al aligned frame released (Local.initial stored empty)
    pub space (fun _ => List.not_mem_nil) (fun _ => room)

theorem Post.caller (out : Post b s t base (Stack.addr (d-192)) lo k g l)
    (p : Plan b) (h : Ready b s base (Stack.addr (d-192)) lo k g l)
    (low : 192 ≤ d) (high : d ≤ initStackSize) (al : d % 8 = 0) :
    Transfer.Caller.Effect s.mem t.mem d := by
  have save : (Insertion.first (Stack.addr (d-192))).toNat = initStackPA.toNat+(d-192+88) :=
    (Transfer.allocationLayout (d-192) (by omega) (by omega)).2
  have scratch := h.stack.start
  refine ⟨out.effect.toShape,?_⟩
  intro q len x w lower upper
  have top := Nat.le_trans upper
    (by decide +kernel : initStackPA.toNat + initStackSize ≤ initRoPA.toNat)
  have header := Nat.le_trans top (Nat.le_trans h.table.above h.headBounds.1)
  have data := Nat.le_trans top (by decide +kernel : initRoPA.toNat ≤ Input.Tail.apPA.toNat)
  refine out.effect.keep w (.inl (by omega)) (.inl (by omega))
    (.inr (Nat.le_trans top (by decide +kernel))) (.inr header)
    (.inr (Nat.le_trans header (Nat.le_trans (Nat.le_add_right _ 32) h.headBounds.2)))
    (.inr (Nat.le_trans data (h.frame.afterDataAt p 0 (by decide)))) ?_
  intro a hit
  exact .inr (Nat.le_trans data ((h.oldHead hit).2.afterDataAt p 1 (by decide)))

theorem Post.shared (out : Post b s t primary sp lo k g l) (p : Plan b)
    (h : Ready b s primary sp lo k g l) {q len x} (w : Word s.mem q len x)
    (table : apart (physical primary) (Insertion.bytes 18) q len := by decide +kernel)
    (low : (Insertion.first sp).toNat + 104 ≤ q.toNat :=
      by exact Nat.le_trans h.stack.below (by decide +kernel))
    (hi : q.toNat + len ≤ Input.Tail.apPA.toNat := by decide +kernel)
    (counter : apart ListId.counter 8 q len := by decide +kernel) : Word t.mem q len x :=
  out.effect.external p h w table low hi counter

end M0.Runtime.Kspace.Pool.LocalInsert
