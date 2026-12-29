import M0.Runtime.FrameAllocator.Take.Code
import M0.Runtime.Metadata.Snapshot.Spec
import M0.Runtime.Metadata.Caller

/-! Keep the saved registers, the two consumed ranges and the empty
early allocator tag separate. New spills reuse the caller's known
slots even though the frame is 224 bytes larger than before. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open Report (Word alloc)
open Iris Iris.BI

def stack := KernelInit.linked.second + frameShift

def called (r : RegMap) := ((r.set 8 (r.get 10)).set 9 (r.get 11)).set 1 returnPC

def Saved (r : RegMap) (m : Memory) : Prop :=
  ∀ x ∈ Caller.callee, Word m (Caller.addr x) 8 (r.get x.1)

abbrev Cached (m : Memory) (a : Arena) (low high : PAddr) :=
  Snapshot.SavedAt (stack+32) m a low high

structure Ready (s : State) (a : Arena) (low high : PAddr) : Prop where
  sp : s.regs.get 2 = KernelInit.linked.second
  slots : ∀ x ∈ Caller.callee, Has s.mem (Caller.addr x) 8
  space : Walk.StackSpace s.mem
  fields : Fields a s.mem low 0 high metaFrame

structure Post (s t : State) (a : Arena) (low high : PAddr) : Prop where
  sp : t.regs.get 2 = stack
  lo : t.regs.get 8 = s.regs.get 10
  hi : t.regs.get 9 = s.regs.get 11
  keeps : ∀ k : BitVec 5, k ∉ [2,10,11,12,13,14,15,16] → t.regs.get k = (called s.regs).get k
  saved : Saved (called s.regs) t.mem
  space : Walk.StackSpace t.mem
  cached : Cached t.mem a low high
  unlocked : Word t.mem alloc 4 0
  empty : Word t.mem (alloc+8) 8 0
  trace : ∃ m n, Writes s.mem m Caller.first 104 ∧
    Writes m n alloc 16 ∧ Writes n t.mem (physical (stack+32)) 32

variable {s t : State} {a : Arena} {low high : PAddr}

theorem Post.shape (post : Post s t a low high) : Shape s.mem t.mem := by
  obtain ⟨_,_,save,lock,cache⟩ := post.trace
  exact (save.toShape.trans lock.toShape).trans cache.toShape

theorem Post.keep {p k v} (post : Post s t a low high) (old : Word s.mem p k v)
    (save : apart Caller.first 104 p k := by decide +kernel)
    (lock : apart alloc 16 p k := by decide +kernel)
    (cache : apart (physical (stack+32)) 32 p k := by decide +kernel) :
    Word t.mem p k v := by
  obtain ⟨_,_,pushed,clear,spill⟩ := post.trace
  exact spill.keep (clear.keep (pushed.keep old save) lock) cache

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : Arena) (low high : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a low high⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Take
