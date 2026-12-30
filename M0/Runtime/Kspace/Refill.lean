import M0.Runtime.Kspace.Link
import M0.Runtime.Kspace.Result
import M0.Runtime.Kspace.Pool.Fallback.Link

/-! The first cache refill consumes the lists actually built during
initialization. It makes no additional promise of available memory.
Preserve the earlier state at the local miss for the caller's return. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation FrameAllocator Metadata Metadata.Borrow Pools
open Format
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

def model (b : BootConfig) := Drain.finalModel b (Mapping.remaining b)
def selected (b : BootConfig) := Pool.GlobalSearch.selected (model b) 3

structure Stock (b : BootConfig) (m : Memory) : Prop where
  free : Word m buddyLockPA 4 0
  lists : Lists.Stored b m (model b)

structure Post (img : Image) (b : BootConfig) (s t : State) : Prop where
  trace : ∃ u, Kspace.Post img s u ∧ Pool.Fallback.Post (model b) 3 u t

variable {b : BootConfig} {s t u : State} {img : Image}

theorem ready (p : Plan b) (stock : Stock b s.mem) (miss : Kspace.Post img s u) :
    Pool.Fallback.Ready b (model b) 3 u := by
  obtain ⟨_,_,_,_,_,_,_,pool⟩ := miss.trace
  exact ⟨by decide,by decide,pool.order,pool.global,pool.sp,miss.service.stack,
    miss.keep stock.free,miss.stored p stock.lists⟩

theorem rows : Console.refillCode ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]

namespace Post
variable (h : Post img b s t)
include h

theorem keep {a k x} (old : Word s.mem a k x)
    (stack : apart initStackPA (Release.depthAt .kspace) a k := by decide +kernel)
    (save : apart Caller.first 104 a k := by decide +kernel)
    (rest : apart (physical Record.ptr) 69 a k := by decide +kernel)
    (port : apart Rust.serialPA 4 a k := by decide +kernel)
    (cache : apart Cache.Enter.borrowPA 8 a k := by decide +kernel)
    (pool : apart Pool.borrowPA 8 a k := by decide +kernel)
    (lock : apart buddyLockPA 4 a k := by decide +kernel) : Word t.mem a k x := by
  obtain ⟨_,miss,global⟩ := h.trace
  have sub {addr : PAddr} {n} (ok : initStackPA.toNat ≤ addr.toNat ∧
      addr.toNat + n ≤ initStackPA.toNat + Release.depthAt .kspace) : apart addr n a k := by
    unfold apart at stack ⊢
    omega
  exact global.keep (miss.keep old stack save rest port cache pool) lock
    (sub (by decide +kernel)) (sub (by decide +kernel))

theorem published (p : Plan b) (old : Drain.Published b (Mapping.remaining b) s.mem) :
    Drain.Published b (Mapping.remaining b) t.mem 1 := by
  obtain ⟨_,miss,global⟩ := h.trace
  have live := miss.published p old
  refine ⟨live.descriptors.transport global.shape ?_,global.stored p live.stored,
    global.keep live.total,global.keep live.count,live.exactSize,live.sum,global.locked,
    live.covers,live.unique,live.distinct⟩
  intro a f j v word small
  have lo := f.afterDataAt p j small
  refine global.keep word ?_ ?_ ?_ <;> exact .inl (Nat.le_trans (by decide +kernel) lo)

theorem localState :
    t.regs.get 8 = 32768 ∧ t.regs.get 9 = 3 ∧ t.regs.get 10 = Buddy.set ∧
    Word t.mem Cache.Enter.borrowPA 8 (-1) ∧ Word t.mem Cache.Enter.countPA 8 0 ∧
    Word t.mem Pool.borrowPA 8 (-1) ∧ Pool.Miss.Empty t.mem ∧ Word t.mem Rust.serialPA 4 2 := by
  obtain ⟨_,miss,global⟩ := h.trace
  obtain ⟨_,_,bytes,order,_,held,empty,borrowed⟩ := miss.ready
  obtain ⟨_,_,_,_,_,_,_,pool⟩ := miss.trace
  refine ⟨(global.keeps 8 (by decide)).trans bytes,global.args.2.1.trans order,global.args.1,
    global.keep held,global.keep empty,global.keep borrowed,?_,global.keep miss.serial⟩
  intro i lo hi
  have ok : ∀ j : Fin 15, let a := Pool.Miss.countPA (3 + j.val)
      apart buddyLockPA 4 a 8 ∧ apart (physical Pool.stack) 9 a 8 ∧
      apart Pool.Fallback.firstSave 104 a 8 := by decide +kernel
  obtain ⟨j,rfl⟩ : ∃ j : Fin 15, i = 3 + j.val := ⟨⟨i - 3,by omega⟩,by simp; omega⟩
  exact global.keep (pool.empty _ lo hi) (ok j).1 (ok j).2.1 (ok j).2.2

/-- Identify the earliest usable list, or certify exhaustion of all
qualifying orders. This uses the stored counts, including their bounds. -/
theorem lookup (stock : Lists.Stored b t.mem (model b)) :
    3 ≤ selected b ∧ selected b ≤ 32 ∧
    (∀ i, 3 ≤ i → i < selected b → (model b).heads i = []) ∧
    (selected b < 32 → t.regs.get 18 = BitVec.ofNat 64 (selected b) ∧
      (model b).heads (selected b) ≠ []) ∧
    (selected b = 32 ↔ ∀ i, 3 ≤ i → i < 32 → (model b).heads i = []) := by
  obtain ⟨_,_,global⟩ := h.trace
  have facts := Pool.GlobalSearch.selected_spec (model b) (by decide : 3 < 32)
  exact ⟨facts.lower,facts.upper,fun _ lo hi => Pool.GlobalSearch.selected_skipped stock
    (by decide) lo hi,fun hit => ⟨global.selected hit,Pool.GlobalSearch.selected_nonempty
      (by decide) hit⟩,Pool.GlobalSearch.exhausted_iff stock (by decide)⟩

end Post
end M0.Runtime.Kspace.Refill
