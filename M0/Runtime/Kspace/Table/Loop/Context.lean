import M0.Runtime.Kspace.Table.Loop.Spec
import M0.Runtime.Kspace.Table.Leave.Link
import M0.Runtime.Kspace.Table.AllocEntry.Result

/-! State shared across successful child allocations. The child count
changes at each insertion. The root reference count, level, lock,
preemption count and saved caller words survive the allocation. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}
open Pool.Transfer (Slots)
open AllocEntry (top Protected)
variable {r : RegMap} {x : BitVec 32} {n : BitVec 16} {a : PAddr} {m m' : Memory} {len : Nat}

structure Context (b : BootConfig) (r : RegMap) (s : State) (root : PAddr) (d : Nat)
    (x : BitVec 32) (l : BitVec 8) : Prop where
  slot : Slot.Frame b root
  region : Memset.Region b.ram root 4096
  room : AllocEntry.Room d
  fits : d + 208 ≤ initStackSize
  oldSP : top d + 112 = r.get 2
  parent : s.regs.get 8 = Slot.va root 0
  gp : s.regs.get 3 = KA.cpuLocal
  saved : Leave.Saved r (top d) s.mem
  guard : Word s.mem (physical KA.preemptInfo) 4 (x+1)
  level : Word s.mem (Slot.pa b root 0 + 3) 1 l
  locked : Word s.mem (Unlock.flag b root) 1 1
  refs : Word s.mem (Slot.pa b root 5) 8 1

structure Iteration (b : BootConfig) (r : RegMap) (s : State) (root : PAddr) (d i : Nat)
    (x : BitVec 32) (l : BitVec 8) (n : BitVec 16) : Prop extends Context b r s root d x l where
  live : Enter.Live s root (top d) i
  count : Word s.mem (Slot.pa b root 0) 2 n

theorem Iteration.point (h : Iteration b r s root d i x l n) : Point b s root d i l :=
  ⟨h.live,h.room,h.slot,h.region,h.level⟩

theorem Iteration.done (h : Iteration b r s root d 512 x l n) :
    Leave.Ready b r s root (top d) x :=
  Leave.primary h.live h.parent h.slot ⟨_,h.locked⟩ h.gp h.guard
    (Leave.layout (d+96) (by have := h.room.aligned; omega) h.fits) h.saved h.oldSP

theorem Context.slotRange (h : Context b r s root d x l) {c : BitVec 5 × BitVec 12}
    (mem : c ∈ Next.tableSave) : Protected b root d (physical (top d + c.2.signExtend 64)) 8 := by
  have area := Slots.area (d+96) 40 72 Next.tableSave (by have := h.room.aligned; omega)
    h.fits (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have bounds := of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem mem))
  change (Slots.first (d+96) 40).toNat ≤ (physical (top d + c.2.signExtend 64)).toNat ∧
    (physical (top d + c.2.signExtend 64)).toNat + 8 ≤ (Slots.first (d+96) 40).toNat + 72 at bounds
  rw [area.start] at bounds
  apply Or.inl
  rw [← h.room.pastSpills,h.room.base]
  have := h.fits
  omega

def Preserves (b : BootConfig) (root : PAddr) (d : Nat) (m m' : Memory) :=
  ∀ {q k v}, Word m q k v → Protected b root d q k → Word m' q k v

theorem Context.keep (h : Context b r s root d x l) (p : Plan b)
    (parent : t.regs.get 8 = s.regs.get 8) (gp : t.regs.get 3 = s.regs.get 3)
    (same : Preserves b root d s.mem t.mem) : Context b r t root d x l := by
  refine ⟨h.slot,h.region,h.room,h.fits,h.oldSP,parent.trans h.parent,gp.trans h.gp,
    fun c hit => ⟨(h.saved c hit).1,same (h.saved c hit).2 (h.slotRange hit)⟩,
    same h.guard (.inr (.inr ⟨rfl,rfl⟩)),same h.level (.inr (.inl ?_)),same h.locked (.inr (.inl ?_)),
    same h.refs (.inr (.inl ?_))⟩
  · rw [show (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 from
      Slot.fieldNat (i := 3) (h.slot.paAligned p 0 (by decide)) (by decide)]
    omega
  · rw [Unlock.flag_nat h.slot p]
    omega
  rw [h.slot.pa_eq p 5 (by decide),h.slot.pa_eq p 0 (by decide)]
  omega

theorem Iteration.enter (h : Iteration b r s root d i x l n) (p : Plan b) {value : PAddr}
    (call : Enter.Post s t root (top d) i value) : Iteration b r t root d i x l n := by
  have desc := Nat.le_trans h.point.endAt (Nat.le_trans (by decide +kernel)
    (h.slot.afterDataAt p 0 (by decide)))
  refine ⟨h.toContext.keep p (call.keeps 8 (by decide)) (call.keeps 3 (by decide)) ?_,
    call.live,call.writes.keep h.count (.inl desc)⟩
  intro q k v word keep
  apply call.writes.keep word
  apply Or.inl
  rcases keep with stack | data | ⟨rfl,rfl⟩
  · exact stack.1
  · omega
  exact Nat.le_trans h.point.endAt (by decide +kernel)

theorem Iteration.restore (h : Iteration b r s root d i x l n) (p : Plan b)
    (out : AllocEntry.Returned b s t root child d n) :
    Iteration b r t root d i x l (n+1) := by
  refine ⟨h.toContext.keep p (out.restored 8 (by decide)) (out.restored 3 (by decide)) out.keep,
    ⟨(out.restored 2 (by decide)).trans h.live.stack,
      (out.restored 18 (by decide)).trans h.live.delta,
      (out.restored 19 (by decide)).trans h.live.one,
      (out.restored 20 (by decide)).trans h.live.counter,
      (out.restored 21 (by decide)).trans h.live.shift,
      (out.restored 22 (by decide)).trans h.live.ptr,
      (out.restored 23 (by decide)).trans h.live.limit,
      out.frame,h.live.layout,out.space⟩,out.count⟩

theorem Iteration.returned (h : Iteration b r s root d i x l n) (p : Plan b)
    (hi : i < 512) (out : AllocEntry.Returned b s t root child d n) :
    Advance.Ready b t root (top d) i child :=
  ⟨(h.restore p out).live,hi,out.tag,out.child,out.value,out.flag⟩

theorem released (p : Plan b) (fr : Slot.Frame b root) (fc : Slot.Frame b child)
    (diff : child ≠ root) : apart (Unlock.flag b child) 1 (Slot.pa b root 0) 64 := by
  have neq : child.toNat ≠ root.toNat := fun eq => diff (BitVec.eq_of_toNat_eq eq)
  have left := (fc.position p).1
  have right := (fr.position p).1
  unfold apart
  rw [Unlock.flag_nat fc p,fc.pa_eq p 0 (by decide),fr.pa_eq p 0 (by decide)]
  omega

theorem Iteration.advance (h : Iteration b r s root d i x l n) (p : Plan b)
    (fc : Slot.Frame b child) (diff : child ≠ root)
    (out : Advance.Post b s t root (top d) i child) : Iteration b r t root d (i+1) x l n := by
  have desc := released p h.slot fc diff
  have high := Unlock.flag_high fc p
  refine ⟨h.toContext.keep p (out.keeps 8 (by decide)) (out.keeps 3 (by decide)) ?_,
    out.live,out.writes.keep h.count (by unfold apart at *; omega)⟩
  intro q k v word keep
  apply out.writes.keep word
  rcases keep with stack | data | ⟨rfl,rfl⟩
  · exact .inr (Nat.le_trans stack.2 (Nat.le_trans (by decide +kernel) high))
  · unfold apart at *
    omega
  exact .inr (Nat.le_trans (by decide +kernel) high)

end M0.Runtime.Kspace.Table.Loop
