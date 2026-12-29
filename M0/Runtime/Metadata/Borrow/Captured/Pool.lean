import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Metadata.Borrow.Publish.Preserve
import Batteries.Tactic.OpenPrivate

/-! During the first borrow the frame metadata upper bound is zero.
The mapper therefore selects the early allocator, whose two cursors
are the ones left after reserving the descriptor array. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL LeanRV64D M0.Early Allocation
open Report (Word alloc)
open private slots location from M0.Runtime.Metadata.Borrow.Entry

set_option maxRecDepth 65536
set_option maxHeartbeats 630000

structure Pool (b : BootConfig) (m : Memory) : Prop where
  tracking : Word m trackingPA 8 0
  fields : Fields b m (remainingLow b).tail 0 (remainingHigh b).tail metaFrame

namespace Pool

variable {b : BootConfig} {m o : Memory} {a : PAddr} {n : Nat}

def Away (a : PAddr) (n : Nat) : Prop :=
  a.toNat + n ≤ trackingPA.toNat ∨ alloc.toNat + 64 ≤ a.toNat

instance (a : PAddr) (n : Nat) : Decidable (Away a n) := by unfold Away; infer_instance

theorem Away.apartAt (sep : Away a n) (q : PAddr) (k : Nat)
    (lo : trackingPA.toNat ≤ q.toNat := by decide +kernel)
    (hi : q.toNat + k ≤ alloc.toNat + 64 := by decide +kernel) : apart a n q k :=
  sep.imp (fun h => Nat.le_trans h lo) (fun h => Nat.le_trans hi h)

theorem transport {arena : Pools.Arena} {tail high : PAddr} {lock : BitVec 32} {f : CallFrame}
    (fields : Fields arena m tail lock high f) (shape : Shape m o)
    (keep : ∀ {q k v}, Word m q k v → alloc.toNat ≤ q.toNat →
      q.toNat+k ≤ alloc.toNat+64 → Word o q k v) : Fields arena o tail lock high f := by
  refine ⟨shape.has fields.stack,shape.whole fields.whole,keep fields.flag ?_ ?_,
    keep fields.active ?_ ?_,keep fields.base ?_ ?_,keep fields.limit ?_ ?_,
    keep fields.second ?_ ?_,keep fields.high ?_ ?_,keep fields.cursor ?_ ?_,
    keep fields.last ?_ ?_⟩
  all_goals decide +kernel

/-- Once the interval is published, edits of trackingPA itself still preserve
both allocator cursors. Only the allocator record needs to be framed. -/
theorem moveFields {arena : Pools.Arena} {tail high : PAddr} {lock : BitVec 32}
    (fields : Fields arena m tail lock high metaFrame) (w : Writes m o a n)
    (sep : apart a n alloc 64 := by decide +kernel) : Fields arena o tail lock high metaFrame := by
  apply transport fields w.toShape
  intro q k v old lo hi
  exact w.keep old (sep.imp (fun h => Nat.le_trans h lo) (fun h => Nat.le_trans hi h))

theorem keep (h : Pool b m) (w : Writes m o a n)
    (sep : Away a n := by decide +kernel) : Pool b o :=
  ⟨w.keep h.tracking (sep.apartAt _ _),moveFields h.fields w (sep.apartAt _ _)⟩

variable {s u v y x t r : State} {count : BitVec 32} {xs : Bytes}

private theorem stacked (sp : s.regs.get 2 = FrameMeta.metaSP) (called : Borrow.Post s u) :
    Writes s.mem u.mem 0 trackingPA.toNat := by
  refine ⟨called.shape,?_⟩
  intro a k value word sep
  apply called.keep word
  have below : slots.all (fun p => decide ((physical p).toNat + 8 ≤ trackingPA.toNat)) = true :=
    by decide +kernel
  intro item hit
  have inside : item.1 ∈ slots := by rw [← location sp]; exact List.mem_map_of_mem hit
  have bound := of_decide_eq_true (List.all_eq_true.mp below _ inside)
  rcases sep with lo | hi
  · exact .inl (Nat.le_trans bound (by simpa using lo))
  exact .inr (Nat.le_trans hi (Nat.zero_le _))

theorem afterPublish {origin : State} (gp : bootGP u.regs)
    (done : Descriptor.Done b origin xs s) (called : Borrow.Post s u)
    (updated : Guard.Post count u v) (cells : FirstCells v.mem) (locked : Acquire.Post v r)
    (root : Root.Post r y) (walk : Writeback.Post y x) (published : Publish.Post x t KA.rootPageTable) :
    Pool b t.mem := by
  have initial := moveFields done.fields (stacked done.stack called)
  have bump := updated.writes
  rw [Guard.counter,show u.regs.get 3 = KA.cpuLocal from gp] at bump
  have guard : Pool b v.mem := ⟨cells.tracking,moveFields initial bump⟩
  have frames := Publish.stackWrites walk
  rw [root.mem] at frames
  exact ((guard.keep locked.writes).keep frames).keep published.writes

end Pool
end M0.Runtime.Metadata.Borrow.Captured
