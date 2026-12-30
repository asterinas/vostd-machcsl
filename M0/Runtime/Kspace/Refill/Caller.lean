import M0.Runtime.Kspace.Refill.Receipt
import M0.Runtime.Kspace.Pool.Exit.Link
import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec

/-! The allocation being returned and the global total used to
rebalance the pools are independent. Track the former in s3 and s4.
Only the latter may change across a successful transfer. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2700000

def granted (b : BootConfig) := Pool.Serve.granted (model b) 3
def block (b : BootConfig) := Pool.Serve.block (model b) 3
instance (b : BootConfig) : Decidable (granted b) := inferInstanceAs (Decidable (Pool.Serve.granted (model b) 3))

structure Caller (b : BootConfig) (r : RegMap) (s : State) : Prop where
  ra : r.get 1 = Cache.Enter.returnPC
  caller : r.get 2 = Next.allocSP
  bytes : r.get 8 = 4096
  sie : r.get 9 = 0
  cache : r.get 18 = Next.cacheSlot
  page : r.get 19 = 4096
  sp : s.regs.get 2 = Pool.stack
  gp : s.regs.get 3 = KA.cpuLocal
  success : s.regs.get 19 = if granted b then 1 else 0
  payload : granted b → s.regs.get 20 = block b
  ptr : s.regs.get 21 = KA.localPool
  global : s.regs.get 22 = Buddy.base
  tag : Word s.mem Pool.tagPA 1 0
  guard : Word s.mem (physical Pool.stack) 8 Buddy.lock
  size : Has s.mem buddySizePA 8
  saved : ∀ x ∈ Pool.Save.spills r, Word s.mem (physical x.1) 8 x.2

variable {img : Image} {b : BootConfig} {r : RegMap} {s t u v w : State}

private theorem save {x : State} (pool : Pool.Post w x)
    (lookup : Pool.Fallback.Post (model b) 3 x u) :
    ∀ y ∈ Pool.Save.spills w.regs, Word u.mem (physical y.1) 8 y.2 := by
  have ok : ∀ i ∈ Pool.Save.slots, let a := physical (Pool.stack + i.2.signExtend 64)
      apart buddyLockPA 4 a 8 ∧ apart (physical Pool.stack) 9 a 8 ∧
      apart Pool.Fallback.firstSave 104 a 8 := by decide +kernel
  intro y hy
  have old := pool.saved y hy
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hy
  exact lookup.keep old (ok i hit).1 (ok i hit).2.1 (ok i hit).2.2

theorem Issued.caller (issue : Issued img b s u v) (p : Plan b) (src : Source img b s)
    (bal : Pool.Balance.Post v w (inputs b)) :
    ∃ r, Caller b r w ∧ w.regs.get 1 = Pool.BalanceCall.returnPC := by
  obtain ⟨x,z,q,miss,lookup,keep,_,done⟩ := issue.trace
  obtain ⟨_,_,entry,_,invoke,_,cache,pool⟩ := miss.trace
  have pub := issue.search.published p src.published
  have current := lookup.guard
  refine ⟨entry.regs,⟨cache.ra,cache.sp.trans invoke.sp,cache.size,
    (cache.keeps 9 (by decide)).trans invoke.sie,cache.cache,cache.page,
    (bal.keeps 2 (by decide)).trans done.sp,
    (bal.keeps 3 (by decide)).trans (done.gp.trans ((lookup.keeps 3 (by decide)).trans pool.gp)),
    (bal.keeps 19 (by decide)).trans done.tag,fun hit => (bal.keeps 20 (by decide)).trans (done.addr hit),
    (bal.keeps 21 (by decide)).trans ((done.regs _ (by decide)).trans ((keep _ (by decide)).trans pool.pool)),
    (bal.keeps 22 (by decide)).trans ((done.regs _ (by decide)).trans ((keep _ (by decide)).trans pool.global)),
    ?_,?_,?_,?_⟩,(bal.keeps _ (by decide)).trans done.ra⟩ <;> rw [bal.mem]
  · exact issue.keep current.2
  · exact issue.keep current.1
  · exact done.shape.has ⟨_,pub.total⟩
  exact Pool.Success.Outside.saved done.keep (save pool lookup)

namespace Caller

theorem resume (h : Caller b r s) (regs : Pool.Transfer.Caller.Restored s.regs t.regs)
    (effect : Pool.Transfer.Caller.Effect s.mem t.mem depth) : Caller b r t := by
  refine ⟨h.ra,h.caller,h.bytes,h.sie,h.cache,h.page,(regs 2 (by decide)).trans h.sp,
    (regs 3 (by decide)).trans h.gp,(regs 19 (by decide)).trans h.success,
    fun hit => (regs 20 (by decide)).trans (h.payload hit),(regs 21 (by decide)).trans h.ptr,
    (regs 22 (by decide)).trans h.global,effect.keep h.tag (by decide +kernel) (by decide +kernel),
    effect.keep h.guard (by decide +kernel) (by decide +kernel),effect.has h.size,?_⟩
  have ok : ∀ i ∈ Pool.Save.slots, let a := physical (Pool.stack + i.2.signExtend 64)
      initStackPA.toNat + depth ≤ a.toNat ∧ a.toNat + 8 ≤ initStackPA.toNat + initStackSize :=
    by decide +kernel
  intro y hy
  have old := h.saved y hy
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hy
  exact effect.keep old (ok i hit).1 (ok i hit).2

theorem ready (h : Caller b r s) {total : PAddr} (count : Word s.mem Buddy.totalPA 8 total)
    (locked : Word s.mem buddyLockPA 4 1) (held : Word s.mem Pool.borrowPA 8 (-1)) :
    Pool.Exit.Ready r s total :=
  Pool.Exit.ready h.sp h.caller h.ptr h.global h.tag h.guard count h.size locked held h.saved

theorem pc (h : Caller b r s) : Pool.Return.exitPC r = Cache.Enter.returnPC := by
  rw [Pool.Return.exitPC,h.ra]; kernel_rfl

end Caller

end M0.Runtime.Kspace.Refill
