import M0.Runtime.Kspace.Pool.Transfer.Pools.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Model
import M0.Runtime.Kspace.Pool.Success.Boot

/-! Count bytes from the actual number of nodes in each bucket.
The natural sum is independent of ID reuse and the machine-word
arithmetic used by the allocator. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model Block)
open Buddy (chunkBytes)
open Serve (granted current block)
open GlobalSearch (selected)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def volume (m : Model) : Nat → Nat
  | 0 => 0
  | n+1 => volume m n + (m.heads n).length * chunkBytes n

def Exact (m : Model) (capacity : Nat) := m.amount.toNat = volume m capacity

variable {m n : Model} {k i req : Nat} {a : PAddr} {xs : List PAddr}

theorem volume_same (eq : m.heads = n.heads) (capacity : Nat) :
    volume m capacity = volume n capacity := by
  induction capacity with
  | zero => rfl
  | succ i ih => rw [volume,volume,eq,ih]

theorem volume_empty (empty : ∀ j, m.heads j = []) (capacity : Nat) :
    volume m capacity = 0 := by
  induction capacity with
  | zero => rfl
  | succ i ih => simp only [volume,ih,empty,List.length_nil,Nat.zero_mul,Nat.add_zero]

theorem volume_step (eq : ∀ j, (n.heads j).length =
      (m.heads j).length + if i = j then 1 else 0)
    (capacity : Nat) : volume n capacity =
      volume m capacity + if i < capacity then chunkBytes i else 0 := by
  induction capacity with
  | zero => simp [volume]
  | succ j ih =>
    rw [volume,volume,ih,eq]
    by_cases same : i = j
    · subst i
      simp only [Nat.lt_irrefl,ite_false,ite_true,Nat.lt_succ_self,Nat.succ_mul]
      omega
    rw [ite_eq_right same,Nat.add_zero]
    have bound : i < j+1 ↔ i < j := by omega
    simp only [bound]
    rw [Nat.add_right_comm]

theorem volume_insert (a : PAddr) (small : k < i) :
    volume (Stock.insert m a k) i = volume m i + chunkBytes k := by
  suffices ∀ j, ((Stock.insert m a k).heads j).length =
      (m.heads j).length + if k = j then 1 else 0 by
    simpa only [ite_eq_left small] using volume_step this i
  intro j
  by_cases eq : k = j
  · subst j; simp [Stock.insert]
  simp [Stock.insert,eq]

theorem volume_pop {cap : Nat} (head : m.heads k = a :: xs) (small : k < cap) :
    volume m cap = volume (Stock.pop m k) cap + chunkBytes k := by
  suffices ∀ j, (m.heads j).length =
      ((Stock.pop m k).heads j).length + if k = j then 1 else 0 by
    simpa only [ite_eq_left small] using volume_step this cap
  intro j
  by_cases eq : k = j
  · subst j; simp [Stock.pop,head]
  simp [Stock.pop,eq]

theorem volume_distribute {cap : Nat} (a : PAddr) (small : k < cap) (lo : req ≤ k) :
    volume (Split.distribute a req k m) cap + chunkBytes req = volume m cap + chunkBytes k := by
  induction k generalizing m with
  | zero =>
    have eq : req = 0 := by omega
    rw [eq]; rfl
  | succ j ih =>
    by_cases eq : req = j+1
    · rw [eq,Split.distribute_done]
    have le : req ≤ j := by omega
    rw [Split.distribute,ite_eq_left le,ih (by omega) le,
      volume_insert _ (by omega),Split.double]
    omega

theorem volume_result {cap : Nat} (head : m.heads k = a :: xs) (small : k < cap)
    (lo : req ≤ k) :
    volume (Success.result m req k a) cap + chunkBytes req = volume m cap := by
  rw [Success.result,volume_same (m := Stock.debit (Success.pending m req k a) req)
    (n := Success.pending m req k a) rfl,Success.pending,
    volume_distribute _ small lo,← volume_pop head small]

theorem Exact.take {cap : Nat} (h : Exact m cap) (head : m.heads k = a :: xs)
    (small : k < cap) (lo : req ≤ k) (bound : req < 32) :
    Exact (Success.result m req k a) cap ∧
    (Success.result m req k a).amount.toNat + chunkBytes req = m.amount.toNat := by
  have delta := volume_result head small lo
  have enough : chunkBytes req ≤ m.amount.toNat := by rw [h,← delta]; omega
  have count := Success.bytes (m := m) (k := k) (a := a) bound enough
  refine ⟨?_,count⟩
  rw [h,← delta] at count
  exact Nat.add_right_cancel count

theorem volume_current (small : req < 32) (hit : granted m req) :
    volume (current m req) 32 + chunkBytes req = volume m 32 := by
  obtain ⟨_,head⟩ := Global.head small hit
  rw [Serve.current,ite_eq_left hit]
  exact volume_result head hit (GlobalSearch.selected_spec m small).lower

theorem Exact.debit (h : Exact m 32) (small : req < 32) :
    Exact (current m req) 32 ∧
    (current m req).amount.toNat + Serve.consumed m req = m.amount.toNat := by
  by_cases hit : granted m req
  · obtain ⟨_,head⟩ := Global.head small hit
    rw [Serve.current,Serve.consumed,ite_eq_left hit,ite_eq_left hit]
    exact h.take head hit (GlobalSearch.selected_spec m small).lower small
  rw [Serve.current,Serve.consumed,ite_eq_right hit,ite_eq_right hit,Nat.add_zero]
  exact ⟨h,rfl⟩

theorem volume_submit (m : Model) (blocks : List Block)
    {cap : Nat} (all : ∀ x ∈ blocks, x.order < cap) :
    volume (m.submit blocks) cap = volume m cap + (blocks.map fun x => chunkBytes x.order).sum := by
  induction blocks generalizing m with
  | nil => rfl
  | cons x tail ih =>
    have small := all x List.mem_cons_self
    change volume ((m.add x.addr x.order).submit tail) cap = _
    rw [ih _ (fun _ mem => all _ (List.mem_cons_of_mem _ mem)),
      volume_same (m := m.add x.addr x.order) (n := Stock.insert m x.addr x.order) rfl,volume_insert _ small,
      List.map_cons,List.sum_cons,Nat.add_assoc]

open M0.Runtime.Pools M0.Regions.Normalize

theorem Exact.boot {b : BootConfig} {c : Cursors} {r : FreeRAM} {s : State} {lock}
    (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
    (pub : Drain.Published b c s.mem lock) : Exact (Drain.finalModel b c) 32 := by
  unfold Exact
  rw [Success.publishedAmount pub,Drain.finalModel,Drain.finish_eq,
    volume_submit _ _ (fun _ hit => Drain.legalOrder p supply cov hit),
    volume_empty (m := Model.initial) (fun _ => rfl),Nat.zero_add,pub.sum]

end M0.Runtime.Kspace.Pool.Transfer.Pools
