import M0.Runtime.Kspace.Pool.Spec
import M0.Runtime.Kspace.Pool.Save.Proof
import M0.Runtime.Kspace.Pool.Borrow.Proof
import M0.Runtime.Kspace.Pool.Order.Proof
import M0.Runtime.Kspace.Pool.Miss.Frame.Proof
import M0.Runtime.Kspace.Pool.Miss.Search.Proof
import M0.Runtime.Kspace.Pool.Miss.Return.Proof

/-! Compose the actual call, repeated visits to the same six instructions,
restoration of the caller and the branch to the global fallback. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early Allocation Metadata FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {s u v w x y t : State}

private def firstSave := Callee.Frame.first Miss.Frame.frameSize Miss.stack

private theorem saved (p : Save.Post s u) (b : Borrow.Post u v) (o : Order.Post v w)
    (f : Miss.Frame.Post w x) (a) (ha : a ∈ Save.spills s.regs) :
    Word x.mem (physical a.1) 8 a.2 := by
  have old := p.saved a ha
  obtain ⟨slot,mem,rfl⟩ := List.mem_map.mp ha
  have ok : ∀ slot ∈ Save.slots, let a := physical (stack + slot.2.signExtend 64)
      apart firstSave 104 a 8 ∧ apart borrowPA 8 a 8 ∧ apart tagPA 1 a 8 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ok slot mem
  refine f.writes.keep ?_ h1
  rw [o.mem]
  exact b.keep old h2 h3

private theorem keep (p : Save.Post s u) (b : Borrow.Post u v) (o : Order.Post v w)
    (f : Miss.Frame.Post w x) {a k z} (old : Word s.mem a k z)
    (st : apart stackPA depth a k) (pool : apart borrowPA 8 a k) : Word x.mem a k z := by
  have sub {addr : PAddr} {n} (ok : stackPA.toNat ≤ addr.toNat ∧
      addr.toNat + n ≤ stackPA.toNat + depth) : apart addr n a k := by
    unfold apart at st ⊢
    omega
  refine f.writes.keep ?_ (sub (by decide +kernel))
  rw [o.mem]
  exact b.keep (p.writes.keep old (sub (by decide +kernel))) pool (sub (by decide +kernel))

private theorem counts (h : Miss.Empty s.mem) (p : Save.Post s u)
    (b : Borrow.Post u v) (o : Order.Post v w) (f : Miss.Frame.Post w x) :
    Miss.Empty x.mem := by
  intro i lo hi
  have ok : ∀ j : Fin 15, let a := Miss.countPA (3 + j.val)
      apart stackPA depth a 8 ∧ apart borrowPA 8 a 8 := by decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j : Fin 15, i = 3 + j.val := ⟨⟨i - 3, by omega⟩, by simp; omega⟩
  exact keep p b o f (h _ lo hi) (ok j).1 (ok j).2

theorem run (h : Ready s) : ∃ t, Route sites entry s exitPC t ∧ Post s t := by
  obtain ⟨u,r1,p⟩ := Save.run h.toReady
  have framed := p.framed h.framed
  have size := p.bytes.trans h.bytes
  obtain ⟨v,r2,b⟩ := Borrow.run (s := u) ⟨p.sp,size,p.pool,
    p.writes.keep h.free (by decide +kernel),framed.has (by decide +kernel)⟩
  obtain ⟨w,r3,o⟩ := Order.run (s := v) ⟨b.alignment.trans (p.alignment.trans h.alignment),
    b.a1,b.a3,b.pool⟩
  have sp := o.sp.trans b.sp
  have wf : Framed w.mem := o.mem.symm ▸ framed.keep b.shape
  obtain ⟨x,r4,f⟩ := Miss.Frame.run (s := w) ⟨sp,by rw [o.order]; decide,wf⟩
  have empty := counts h.empty p b o f
  obtain ⟨y,r5,q⟩ := Miss.Search.run (s := x) ⟨f.order.trans o.order,f.a0.trans o.pool,empty⟩
  obtain ⟨t,r6,e⟩ := Miss.Return.run (s := y) (r := w.regs)
    ⟨q.sp.trans f.sp,by rw [q.mem]; exact f.saved,o.ra,sp⟩
  have reached := (((((Route.exactRun r1).append (.exactRun r2)).append
    (.exactRun r3)).append (.exactRun r4)).append r5).append (.exactRun r6)
  refine ⟨t,reached,e.a0,e.sp,e.gp.trans (q.gp.trans (f.gp.trans (o.gp.trans (b.gp.trans p.gp)))),
    e.s0.trans (o.s0.trans b.size),e.s1.trans o.savedOrder,e.s2.trans o.savedPool,
    e.s3,e.s5.trans (o.s5.trans b.pool),e.s6.trans o.global,e.ra.trans o.ra,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [e.mem,q.mem]
  · refine f.writes.keep ?_ (by decide +kernel)
    rw [o.mem]
    exact b.held
  · refine f.writes.keep ?_ (by decide +kernel)
    rw [o.mem]
    exact b.tag
  · exact empty
  · exact saved p b o f
  · have shape : Shape u.mem w.mem := o.mem.symm ▸ b.shape
    exact (p.writes.toShape.trans shape).trans f.writes.toShape
  · exact keep p b o f

end M0.Runtime.Kspace.Pool
