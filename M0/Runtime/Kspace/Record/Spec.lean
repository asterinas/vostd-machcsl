import M0.Runtime.Kspace.Record.Code
import M0.Runtime.FrameAllocator.Release.Spec
import M0.Runtime.FrameAllocator.Take.Save

/-! The page-table builder takes the descriptor segment in s0 and s1.
The constructor overwrites the first eleven saved registers and keeps
the last two slots from the allocator frame. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

abbrev stack := WriteLog.Place.caller .kspace
abbrev ptr := WriteLog.Place.record .kspace
def fmt := messagePtr

/-- One stack adjustment followed by one store per newly saved register. -/
def spilled := Caller.callee.take (save.length - 1)

structure Ready (s : State) : Prop where
  sp : s.regs.get 2 = KernelInit.linked.second
  slots : ∀ x ∈ Caller.callee, Has s.mem (Caller.addr x) 8
  untouched : ∀ x ∈ Caller.callee, x ∉ spilled → Word s.mem (Caller.addr x) 8 (s.regs.get x.1)
  space : Walk.StackSpace s.mem
  level : Word s.mem Logger.logPA 1 8

structure Post (s t : State) : Prop where
  sp : t.regs.get 2 = stack
  ra : t.regs.get 1 = exitPC
  arg : t.regs.get 10 = ptr
  lo : t.regs.get 9 = s.regs.get 8
  hi : t.regs.get 18 = s.regs.get 9
  keeps : ∀ k : BitVec 5, k ∉ [1,2,9,10,11,12,13,18] → t.regs.get k = s.regs.get k
  saved : Take.Saved (s.regs.set 1 returnPC) t.mem
  fields : WriteLog.Place.Static t.mem fmt len
  trace : ∃ m, Writes s.mem m Caller.first 104 ∧ Writes m t.mem (physical ptr) 69

def Entered (s t : State) : Prop :=
  ∃ r, Post s r ∧ WriteLog.Post r t fmt len .kspace

variable {s t : State}

theorem Post.shape (h : Post s t) : Shape s.mem t.mem := by
  obtain ⟨_,push,record⟩ := h.trace
  exact push.toShape.trans record.toShape

theorem Post.keep {a k v} (h : Post s t) (old : Word s.mem a k v)
    (save : apart Caller.first 104 a k := by decide +kernel)
    (rest : apart (physical ptr) 69 a k := by decide +kernel) : Word t.mem a k v := by
  obtain ⟨_,push,record⟩ := h.trace
  exact record.keep (push.keep old save) rest

theorem Post.ready (h : Post s t) (space : Walk.StackSpace s.mem)
    (custom : Word s.mem (Logger.logPA+24) 1 0)
    (serial : Word s.mem Rust.serialPA 4 2) :
    WriteLog.Ready t fmt len .kspace :=
  ⟨h.sp,h.arg,fun hit => h.shape.has (space hit),h.keep custom,h.keep serial,h.fields⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := KA.writeLog
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

def enterContract (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := KA.fmtWrite
  code := rows ++ WriteLog.rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Entered s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Record
