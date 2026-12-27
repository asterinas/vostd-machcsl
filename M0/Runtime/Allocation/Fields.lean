import M0.Runtime.Allocation.Memory
import M0.Runtime.Allocation.Progress

/-! The allocator lock is acquired with a word-sized AMO and released
with a byte store. The other three bytes stay zero. The model records
the actual stores and keeps the seven published doublewords separate. -/

namespace M0.Runtime.Allocation
open M0.Regions.Normalize
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

private theorem zero_low (s : Span) (a : PAddr) (h : s.read a 4 = 1) :
    (s.set a 1 (some 0)).read a 4 = 0 := by
  apply read_word
  intro j hj
  have old := nth_read s.bytes (s.offset a) 4 j hj
  change nthByte (s.read a 4) j = _ at old
  rw [h] at old
  change write s.bytes (s.offset a) 1 0 (s.offset a+j) = _
  rw [write]
  split
  · have ej : j = 0 := by omega
    subst j
    rw [Nat.add_sub_cancel_left]
    decide +kernel
  · rw [← old]
    have e : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases e with rfl | rfl | rfl <;> decide +kernel

theorem release {m : Memory} {a : PAddr} (entire : Whole a 4 m) (old : Word m a 4 1) :
    Has m a 1 ∧ Word (put a 1 0 m) a 4 0 := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    rw [put]
    split
    · rename_i hit
      have h := entire _ List.mem_cons_self hit
      exact ⟨⟨_, (head_word hit).mpr rfl⟩, (head_word (s := s.set a 1 (some 0)) h).mpr
        (zero_low s a ((head_word h).mp old))⟩
    · rename_i miss
      have skip : s.covers a 4 ≠ true := by
        intro full
        apply miss
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
        omega
      obtain ⟨⟨w,hw⟩, h⟩ := ih (fun t ht => entire t (List.mem_cons_of_mem _ ht))
        ((cons_word skip).mp old)
      exact ⟨⟨w, (cons_word miss).mpr hw⟩, (cons_word skip).mpr h⟩

def imageBank : RamBank := ⟨0x80200000, 0x90000⟩

/-- Requirements on the single stack spill used by this leaf function. -/
structure CallFrame where
  sp : PAddr
  mapped : physical (sp - 8) = KA.highPA (sp - 8)
  legal : Early.legal (sp - 8) 8 imageBank = true
  below : (KA.highPA (sp - 8)).toNat + 8 ≤ alloc.toNat

def CallFrame.slot (f : CallFrame) := KA.highPA (f.sp - 8)

theorem CallFrame.before (f : CallFrame) (a : PAddr) (n : Nat)
    (h : alloc.toNat ≤ a.toNat := by decide +kernel) : apart f.slot 8 a n :=
  Or.inl (Nat.le_trans f.below h)

theorem CallFrame.after (f : CallFrame) (a : PAddr) (n : Nat)
    (h : alloc.toNat ≤ a.toNat := by decide +kernel) : apart a n f.slot 8 :=
  Or.inr (Nat.le_trans f.below h)

def callerSP := KernelInit.linked.second - 0x50
def savedPC := KA.highPA (callerSP - 8)
def apFrame : CallFrame := ⟨callerSP,by decide +kernel,by decide +kernel,by decide +kernel⟩
def metaFrame : CallFrame :=
  ⟨KernelInit.linked.second - 0x160,by decide +kernel,by decide +kernel,by decide +kernel⟩
def bump := alloc + 0x30

structure Fields (b : BootConfig) (m : Memory) (tail : PAddr) (lock : BitVec 32 := 0)
    (upper : PAddr := Pools.highStart (layoutFor b)) (f : CallFrame := apFrame) : Prop where
  stack : Has m f.slot 8
  whole : Whole alloc 4 m
  flag : Word m alloc 4 lock
  active : Word m (alloc + 8) 8 1
  base : Word m (alloc + 0x10) 8 (table b)
  limit : Word m (alloc + 0x18) 8 (Pools.lowEnd (layoutFor b))
  second : Word m (alloc + 0x20) 8 (Pools.highStart (layoutFor b))
  high : Word m (alloc + 0x28) 8 (Pools.highEnd (layoutFor b))
  cursor : Word m bump 8 tail
  last : Word m (alloc + 0x38) 8 upper

namespace Fields
variable {b : BootConfig} {m : Memory} {tail upper : PAddr} {f : CallFrame} {lock : BitVec 32}

theorem save (h : Fields b m tail lock upper f) (pc : PAddr) :
    Fields b (put f.slot 8 pc m) tail lock upper f :=
  ⟨h.stack.put _ _ _, h.whole.put _ _ _, other h.flag (f.before _ _) _,
   other h.active (f.before _ _) _, other h.base (f.before _ _) _,
   other h.limit (f.before _ _) _, other h.second (f.before _ _) _,
   other h.high (f.before _ _) _, other h.cursor (f.before _ _) _,
   other h.last (f.before _ _) _⟩

theorem acquire (h : Fields b m tail 0 upper f) : Fields b (put alloc 4 1 m) tail 1 upper f :=
  ⟨h.stack.put _ _ _, h.whole.put _ _ _, same ⟨_,h.flag⟩ _,
   other h.active (by decide +kernel) _, other h.base (by decide +kernel) _,
   other h.limit (by decide +kernel) _, other h.second (by decide +kernel) _,
   other h.high (by decide +kernel) _, other h.cursor (by decide +kernel) _,
   other h.last (by decide +kernel) _⟩

theorem commit (h : Fields b m tail 1 upper f) (newTail : PAddr) :
    Fields b (put bump 8 newTail m) newTail 1 upper f :=
  ⟨h.stack.put _ _ _, h.whole.put _ _ _, other h.flag (by decide +kernel) _,
   other h.active (by decide +kernel) _, other h.base (by decide +kernel) _,
   other h.limit (by decide +kernel) _, other h.second (by decide +kernel) _,
   other h.high (by decide +kernel) _, same ⟨_,h.cursor⟩ _,
   other h.last (by decide +kernel) _⟩

theorem commitHigh (h : Fields b m tail 1 upper f) (newTail : PAddr) :
    Fields b (put (alloc + 0x38) 8 newTail m) tail 1 newTail f :=
  ⟨h.stack.put _ _ _, h.whole.put _ _ _, other h.flag (by decide +kernel) _,
   other h.active (by decide +kernel) _, other h.base (by decide +kernel) _,
   other h.limit (by decide +kernel) _, other h.second (by decide +kernel) _,
   other h.high (by decide +kernel) _, other h.cursor (by decide +kernel) _,
   same ⟨_,h.last⟩ _⟩

theorem unlock (h : Fields b m tail 1 upper f) : Fields b (put alloc 1 0 m) tail 0 upper f :=
  ⟨h.stack.put _ _ _, h.whole.put _ _ _, (release h.whole h.flag).2,
   other h.active (by decide +kernel) _, other h.base (by decide +kernel) _,
   other h.limit (by decide +kernel) _, other h.second (by decide +kernel) _,
   other h.high (by decide +kernel) _, other h.cursor (by decide +kernel) _,
   other h.last (by decide +kernel) _⟩

theorem report (h : Fields b m (dst b (b.harts - 1))) : Report.Allocator b m :=
  ⟨h.flag, h.active, h.base, h.limit, h.second, h.high, h.cursor, h.last⟩

end Fields

def locked (m : Memory) (pc : PAddr) (f : CallFrame := apFrame) := put alloc 4 1 (put f.slot 8 pc m)

def returned (m : Memory) (pc newTail : PAddr) (f : CallFrame := apFrame) :=
  put alloc 1 0 (put bump 8 newTail (locked m pc f))

theorem Fields.returned {b : BootConfig} {m : Memory} {tail upper : PAddr} {f : CallFrame}
    (h : Fields b m tail 0 upper f) (pc newTail : PAddr) : Fields b (returned m pc newTail f) newTail 0 upper f :=
  (((h.save pc).acquire).commit newTail).unlock

theorem saved {b : BootConfig} {m : Memory} {tail upper : PAddr} {f : CallFrame}
    (h : Fields b m tail 0 upper f) (pc newTail : PAddr) : Word (returned m pc newTail f) f.slot 8 pc :=
  other (other (other (same h.stack pc) (f.after _ _) _)
    (f.after _ _) _) (f.after _ _) _

end M0.Runtime.Allocation
