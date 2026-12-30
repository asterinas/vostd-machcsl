import M0.Runtime.Kspace.Table.DirectMap.Replace.Pass.Spec
import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Spec
import M0.Runtime.Kspace.Table.DirectMap.Initial.Spec

/-! Call Entry::replace with the guarded page, its old PTE and the
index selected by the cursor. The old PTE is unrestricted. The
empty page owned by the kernel is an application of this contract. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit va : PAddr} {m : Memory}

variable {root child : PAddr}

def depth (d : Nat) := d-256

/-- The read is performed after the spill. State exactly which
cursor fields must still be readable at that point. -/
structure Input (s : State) (a : PAddr) (n : Nat) (l : Page) (base va : PAddr) : Prop where
  opening : Prologue.Ready s n
  read : ∀ {u}, Prologue.Post s u n → Read.Ready u a l base va

structure Visit (s t : State) (n : Nat) (l : Page) (base va pte : PAddr) (i : Nat) : Prop where
  trace : ∃ u v, Prologue.Post s u n ∧ Read.Post u v l pte base va i ∧
    Pass.Post v t n (base + Check.slotOffset l) pte (Table.Enter.ord i)

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (n : Nat) (l : Page) (base va : PAddr)
    (i : Nat) (f : Bytes) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Visit s t n l base va (Table.Enter.selected f i) i⌝ ∗
    t.own cpu ∗ block a 4096 f

structure Ready (s : State) (a : PAddr) (d : Nat) (limit : PAddr) (va : PAddr := direct 0) :
    Prop where
  room : Cursor.Room d
  lower : 256 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Enter.sp d
  receiver : s.regs.get 10 = Enter.sp d + 24
  cursor : s.regs.get 11 = Stack.addr d + 48
  item : s.regs.get 12 = Stack.addr d + 208
  object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) va
  aligned : a.toNat % 4096 = 0

structure Post (s t : State) (a : PAddr) (d : Nat) (limit pte : PAddr)
    (va : PAddr := direct 0) (idx : Nat := Check.idx limit) : Prop where
  lower : 256 ≤ d
  ra : t.regs.get 1 = returnPC
  stack : t.regs.get 2 = Stack.addr (depth d)
  receiver : t.regs.get 8 = Enter.sp d + 24
  cursor : t.regs.get 9 = Stack.addr d + 48
  result : t.regs.get 10 = Stack.addr (depth d) + 8
  entryPtr : t.regs.get 11 = Stack.addr (depth d) + 24
  item : t.regs.get 12 = Stack.addr d + 208
  start : t.regs.get 18 = va
  level : t.regs.get 19 = Cursor.level limit
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,13,14,15,18,19] →
    t.regs.get k = s.regs.get k
  object : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48) va
  record : Pass.Record t.mem (depth d) (Check.guardVA limit d) pte (Table.Enter.ord idx)
  saved : Prologue.Saved (depth d) s.regs t.mem
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (Prologue.base (depth d)) 48 ∧
    Writes m t.mem (Pass.base (depth d)) 24
  writes : Writes s.mem t.mem (physical (Stack.addr (depth d) + 24)) 72

theorem fromBranchAt (room : Cursor.Room d) (lower : 256 ≤ d)
    (space : Walk.StackSpace t.mem)
    (post : Branch.PostAt s t false (Enter.sp d) (Stack.addr d + 48) (Stack.addr d + 208))
    (obj : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48) va)
    (aligned : a.toNat % 4096 = 0) : Ready t a d limit va :=
  ⟨room,lower,space,post.stack,post.first,post.second,post.third,obj,aligned⟩

theorem fromBranch (room : Cursor.Room d) (lower : 256 ≤ d)
    (space : Walk.StackSpace t.mem) (narrow : Cursor.wide limit = false)
    (post : Branch.Post s t limit (Enter.sp d) (Stack.addr d + 48) (Stack.addr d + 208))
    (obj : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48))
    (aligned : a.toNat % 4096 = 0) : Ready t a d limit := by
  apply fromBranchAt (s := s) room lower space _ obj aligned
  rw [← narrow]
  exact post

theorem fromInitial (room : Cursor.Room d) (lower : 256 ≤ d)
    (narrow : Cursor.wide limit = false) (post : Initial.Post s t root child limit d)
    (aligned : child.toNat % 4096 = 0) : Ready t child d limit := by
  have obj := post.object
  rw [Cursor.Find.chosen,narrow] at obj
  obtain ⟨_,_,setup,read,branch⟩ := post
  apply fromBranch room lower _ narrow branch obj aligned
  rw [branch.mem,read.mem]
  exact setup.space

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (limit : PAddr) (f : Bytes)
    (va : PAddr := direct 0) (idx : Nat := Check.idx limit) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t a d limit (Table.Enter.selected f idx) va idx⌝ ∗
    t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Replace
