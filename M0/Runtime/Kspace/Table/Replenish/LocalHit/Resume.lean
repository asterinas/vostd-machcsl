import M0.Runtime.Kspace.Table.Replenish.LocalHit.Balance

/-! A no-transfer result leaves the whole allocation available for
restoring the page cache. Both the result tag and the returned page
come from the local list, independently of the saved caller registers. -/
namespace M0.Runtime.Kspace.Table.Replenish.LocalHit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
open Cache.Refill (poolSP stamp)
variable {key : BitVec 32} {j : Nat}
    (h : Prior img b s t root d old y r₀ q)
    (ready : LocalTake.Ready b t q (d-384) 3 (order y) a xs Local.primary y.g y.l)
    (done : LocalTake.Post b t u q (d-384) 3 (order y) a Local.primary y.g y.l)
    (call : BalanceCall.Post (u.set 19 1) v)

variable (step : Balance.Post v w (localBalance y d b.harts))
include h ready done call step

theorem resume : Cache.Refill.Resume.Ready s w r₀ d old (localBlock y) true := by
  have mem : w.mem = u.mem := step.mem.trans call.mem
  have keep : ∀ k ∈ ([2,21,23,24,25,26,27] : List (BitVec 5)), w.regs.get k = q.get k := by
    intro k hk
    have safe : ∀ i ∈ ([2,21,23,24,25,26,27] : List (BitVec 5)),
        i ∉ [5,6,10,11,12,13,14,15,16,17] ∧ i ∉ [1,10,11,19,20] ∧ i ≠ 19 ∧
        i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
    obtain ⟨s₁,s₂,ne,s₃⟩ := safe k hk
    refine (step.keeps k s₁).trans ((call.keeps k s₂).trans (Eq.trans ?_ (done.regs k s₃)))
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right ne]
  have got : localBlock y = a := by rw [localBlock,ready.head]; rfl
  refine ⟨h.caller,?_,h.input.ready.room,h.input.ready.stack,
    (keep _ (by decide)).trans h.callee.sp,?_,(keep _ (by decide)).trans h.callee.pool,
    (step.keeps _ (by decide)).trans (call.tag.trans done.tag),
    fun _ => (step.keeps _ (by decide)).trans (call.addr.trans (done.payload.trans got.symm)),
    ?_,?_,?_,?_,?_⟩
  · rw [mem]
    exact suspended h ready done
  · exact (step.keeps _ (by decide)).trans ((call.keeps _ (by decide)).trans (done.gp.trans h.gp))
  · intro i hi
    exact (keep i (List.mem_append_right [2,21] hi)).trans (h.callee.upper i hi)
  · rw [mem]; exact fixed ready done h.post.held.empty
  · rw [mem]; exact fixed ready done h.post.held.cpu
  · rw [mem]; exact fixed ready done h.post.held.count
  rw [mem]
  exact fun _ i => done.effect.has (h.slots i)

end M0.Runtime.Kspace.Table.Replenish.LocalHit
