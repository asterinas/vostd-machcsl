import M0.Runtime.Kspace.Table.Boot.Child
import M0.Runtime.Kspace.Table.Pages.Batch
import M0.Runtime.Kspace.Table.Pages.Pop

/-! Carry the cache reserve through the constructor. The descriptor
of the root is outside every cached page, including when several
descriptors occupy the same physical metadata page. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
variable {d : Nat} {xs : List PAddr} {old : PAddr}

theorem afterOpen (p : Plan b) (h : Client b s a sp x) (layout : Enter.Layout sp)
    (other : a ∉ xs) (pages : Pages b s.mem xs old)
    (opened : Opened b s u a sp x) : Pages b u.mem xs old := by
  obtain ⟨v,w,claim,clear,held⟩ := opened.trace
  obtain ⟨y,z,_,guard,lock,_,rfl,_⟩ := held.trace
  obtain ⟨m,write,result⟩ := claim.writes
  have frame := h.ready.frame
  have afterClaim := pages.descriptor p frame other write (Nat.le_refl _) (Nat.le_refl _)
  have below := rootBelow layout
  have stack := afterClaim.stack p result (by rw [layout.first]; omega)
  have primary := (clear.keep 3 (by decide)).trans (retained p h claim).1
  rw [← clear.mem] at stack
  have afterGuard := stack.lower p (guard.primary primary).2 (by decide +kernel) (by decide +kernel)
  have flag := Claim.flagPos p frame
  have held := afterGuard.descriptor p frame other lock.writes (by omega) (by omega)
  exact held.stack p (Enter.setupWrites z a sp) below

theorem cache (p : Plan b) (hit : Refill.granted b) (ordinary : ¬ Refill.recursive b)
    (h : Client b s (Refill.block b) (AllocEntry.top d) x)
    (src : Refill.Source img b v) (prior : Refill.Complete img b v s)
    (room : AllocEntry.Room d) (out : Opened b s t (Refill.block b) (AllocEntry.top d) x) :
    Pages b t.mem (Cache.Hit.batch (Refill.block b) 7) (Refill.freeAfter b) := by
  obtain ⟨mid,_,post⟩ := prior
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨_,_,returned,_,dispatch⟩ := post
  have other := Pages.headFree (returned.receipt.interior hit).toBlock
  exact afterOpen p h room.frame other (Pages.returned p src hit returned dispatch h.ready.pub) out

end M0.Runtime.Kspace.Table.Boot
