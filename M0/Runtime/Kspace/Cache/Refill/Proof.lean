import M0.Runtime.Kspace.Cache.Refill.Save
import M0.Runtime.Kspace.Pool.Borrow.Proof
import M0.Runtime.Kspace.Pool.Order.Proof
import M0.Runtime.Kspace.Pool.Miss.Frame.Proof

/-! Stack placement is discharged before entering the order-three
search. The cache and the pool have distinct borrow flags. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s u v w x y t : State} {d : Nat}

theorem stampApart (r : Room d) : apart (stamp d) 1 Pool.borrowPA 8 := by
  obtain ⟨lo,mid,hi⟩ := r.bound
  exact .inl (Nat.le_trans (show (stamp d).toNat + 1 ≤ initRoPA.toNat by omega)
    (by decide +kernel))

theorem borrowReady (h : Ready s d) (jump : Next.Request.Post s u) (entered : Enter.Post u v)
    (saved : Saved v w d) : Pool.Borrow.Ready w (poolSP d) := by
  have data : initRoPA.toNat ≤ Pool.borrowPA.toNat := by decide +kernel
  obtain ⟨_,mid,hi⟩ := h.room.bound
  have stock := (writes h jump).keep h.pool (.inl (Nat.le_trans h.room.below data))
  have flag := entered.writes.keep stock (by decide +kernel)
  have cell := poolSpace h jump entered h.room.tag.2.1
  exact ⟨saved.sp,saved.bytes.trans entered.bytes,saved.pool,
    saved.writes.keep flag (.inl (by omega)), Segment.narrow (saved.writes.has cell) (by decide)⟩

theorem localSpace (h : Ready s d) (jump : Next.Request.Post s u) (entered : Enter.Post u v)
    (saved : Saved v w d) (held : Pool.Borrow.Post w x (poolSP d))
    (order : Pool.Order.Post x y) : Walk.StackSpace y.mem := by
  rw [order.mem]
  exact fun hit => held.shape.has (saved.writes.has (poolSpace h jump entered hit))

theorem beginSearch (h : Ready s d) (jump : Next.Request.Post s u) (entered : Enter.Post u v)
    (saved : Saved v w d) (held : Pool.Borrow.Post w x (poolSP d))
    (order : Pool.Order.Post x y) :
    ∃ t, Early.run Pool.Miss.Frame.entry y Pool.Miss.Frame.sites imageBank = some (exitPC,t) ∧
      Pool.Miss.Frame.Post y t (localSP d) :=
  Pool.Miss.Frame.runAt (push := Pool.Miss.Frame.prologue) (test := Pool.Miss.Frame.check)
    0x16a (by kernel_rfl) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)
    ((congrArg (· + Pool.Miss.frameShift) (order.sp.trans held.sp)).trans h.room.localStep)
    h.room.alloc.1 (localSpace h jump entered saved held order) (by rw [order.order]; decide)

theorem post (h : Ready s d) (trace : Trace s t d) : Post s t d := by
  obtain ⟨_,_,_,_,last,jump,entered,saved,held,order,_,frame⟩ := trace.steps
  have space : Walk.StackSpace last.mem := localSpace h jump entered saved held order
  exact ⟨trace,frame.sp,frame.gp.trans (order.gp.trans (held.gp.trans saved.gp)),
    frame.order.trans order.order,frame.a0.trans order.pool,fun hit => frame.writes.has (space hit)⟩

end M0.Runtime.Kspace.Cache.Refill
