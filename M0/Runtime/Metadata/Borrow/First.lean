import M0.Runtime.Metadata.Borrow.Preserve
import M0.Runtime.Metadata.Borrow.Guard.Spec

/-! State of the boot page table on its first borrow. The stack
epilogues, allocator stores, descriptor initialization, borrow frame
and guard update all preserve these three distinct fields. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open Report (Word)
open private slots location from M0.Runtime.Metadata.Borrow.Entry

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

structure FirstCells (m : Memory) : Prop where
  lock : Word m 0x8028c158 4 0
  dismiss : Word m 0x8028b820 1 0
  empty : Word m 0x8028c160 8 0

variable {b : BootConfig} {s t u out : State} {m rest : Memory} {r q : RegMap}
    {xs ys data : Bytes} {n : Nat} {x : BitVec 32}

namespace FirstCells

def field (a : PAddr) (k : Nat) :=
  (a = 0x8028c158 ∧ k = 4) ∨ (a = 0x8028b820 ∧ k = 1) ∨ (a = 0x8028c160 ∧ k = 8)

theorem move (h : FirstCells m)
    (keep : ∀ {a k}, field a k → Word m a k 0 → Word rest a k 0) : FirstCells rest :=
  ⟨keep (.inl ⟨rfl,rfl⟩) h.lock,keep (.inr (.inl ⟨rfl,rfl⟩)) h.dismiss,
    keep (.inr (.inr ⟨rfl,rfl⟩)) h.empty⟩

theorem newStack (h : FirstCells (Node.Cpus.memory xs m)) (ys : Bytes) :
    FirstCells (Node.Cpus.memory ys m) := by
  apply h.move
  intro a k cell old
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a k ≠ true := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp old)

theorem release (h : FirstCells (Node.Cpus.memory xs m))
    (released : Format.Console.Unlock.Post b ys m q rest) :
    FirstCells (frame q ys rest).mem := by
  apply (h.newStack ys).move
  intro a k cell old
  apply released.writes.keep old
  rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem descriptors (h : FirstCells s.mem) (p : Plan b) (d : Descriptor.Through b s data t n) :
    FirstCells t.mem := by
  obtain ⟨v,entry,init⟩ := d.execution
  apply h.move
  intro a k cell word
  have lo : a.toNat + k ≤ Input.Tail.apPA.toNat ∧ a.toNat < Input.Tail.apPA.toNat := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  have miss : (Descriptor.spanFor b data).covers a k ≠ true := by
    intro hit
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le lo.2 (Descriptor.above p)) (View.inside_iff.mpr hit).1
  have old : Word (Descriptor.extend b s data).mem a k 0 := (cons_word miss).mpr word
  refine init.keep ?_ (.inr (Nat.le_trans lo.1 (Descriptor.above p)))
  have sep : apart metaFrame.slot 8 a k ∧ apart Report.alloc 4 a k ∧
      apart bump 8 a k ∧ apart (Report.alloc+0x38) 8 a k ∧ apart Report.alloc 1 a k := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨slot,lock,low,high,unlock⟩ := sep
  have step := other (other old slot Descriptor.returnPC) lock (1 : BitVec 32)
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]
    exact other (other step low _) unlock _
  rw [e]
  exact other (other step high _) unlock _

private theorem clear {a : PAddr} {k : Nat} (cell : field a k) :
    ∀ v ∈ slots, apart (physical v) 8 a k := by
  have test : slots.all (fun v => decide (apart (physical v) 8 a k)) = true := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact fun v hv => of_decide_eq_true (List.all_eq_true.mp test _ hv)

theorem borrow (h : FirstCells t.mem) (sp : t.regs.get 2 = FrameMeta.metaSP) (post : Post t u) :
    FirstCells u.mem := by
  apply h.move
  intro a k cell word
  apply post.keep word
  intro item hi
  apply clear cell
  rw [← location sp]
  exact List.mem_map_of_mem hi

theorem inc (h : FirstCells u.mem) (gp : bootGP u.regs) (post : Guard.Post x u out) :
    FirstCells out.mem := by
  apply h.move
  intro a k cell word
  apply post.writes.keep word
  rw [Guard.counter,show u.regs.get 3 = KA.cpuLocal from gp]
  rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end FirstCells

theorem firstAfterGuard (p : Plan b) (before : FirstCells (frame r xs m).mem)
    (released : Format.Console.Unlock.Post b ys m q rest)
    (done : Descriptor.Through b (frame q ys rest) data t n)
    (called : Post t u) (updated : Guard.Post x u out) :
    bootGP out.regs ∧ FirstCells out.mem := by
  have gp : bootGP u.regs := by
    unfold bootGP
    rw [called.regs]
    exact done.gp.trans released.gp
  constructor
  · unfold bootGP
    rw [updated.regs]
    exact gp
  exact (((FirstCells.release before released).descriptors p done).borrow done.stack called).inc gp updated

end M0.Runtime.Metadata.Borrow
