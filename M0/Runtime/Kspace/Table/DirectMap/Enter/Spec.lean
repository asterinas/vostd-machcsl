import M0.Runtime.Kspace.Table.DirectMap.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Spec
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.Kspace.Table.Clear.Spec

/-! A nonempty direct-map request at its natural level. The stack
depth, physical limit and guarded page are independent parameters. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit : PAddr} {l : Depth} {m n : Memory}

def sp (d : Nat) := Stack.addr (d-160)
def slots : Saves := (Callee.Frame.slots 160).take 12

def Saved (d : Nat) (r : RegMap) (m : Memory) : Prop :=
  ∀ c ∈ slots, Read imageBank m (sp d + c.2.signExtend 64) 8 (r.get c.1)

structure Request (m : Memory) (d : Nat) (limit : PAddr) : Prop where
  present : Read imageBank m (Stack.addr d + 208) 1 1
  level : Read imageBank m (Stack.addr d + 209) 1 (first limit).level
  flags : Read imageBank m (Stack.addr d + 210) 2 0x304
  kind : Read imageBank m (Stack.addr d + 212) 1 2
  address : Read imageBank m (Stack.addr d + 216) 8 0

structure Ready (s : State) (a : PAddr) (d : Nat) (limit : PAddr) : Prop where
  room : Cursor.Room d
  range : Cursor.Range limit
  depth : 160 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  cursor : s.regs.get 10 = Stack.addr d + 48
  arg : s.regs.get 11 = Stack.addr d + 208
  request : Request s.mem d limit
  object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48)

theorem fromInvoke (room : Cursor.Room d) (range : Cursor.Range limit) (depth : 160 ≤ d)
    (post : Invoke.Post u s d limit (first limit))
    (object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48)) :
    Ready s a d limit :=
  ⟨room,range,depth,post.space,post.stack,post.cursor,post.arg,
    ⟨post.present,post.level,post.flags,post.kind,post.address⟩,object⟩

structure Post (s t : State) (a : PAddr) (d : Nat) (limit : PAddr) : Prop where
  cursor : t.regs.get 8 = Stack.addr d + 48
  level : t.regs.get 21 = Cursor.level limit
  factor : t.regs.get 20 = (first limit).factor
  bias : t.regs.get 22 = Clear.delta
  stack : t.regs.get 2 = sp d
  arg : t.regs.get 9 = Stack.addr d + 208
  start : t.regs.get 10 = direct 0
  size : t.regs.get 12 = limit
  keeps : ∀ k : BitVec 5, k ∉ [2,8,9,10,11,12,13,14,20,21,22] →
    t.regs.get k = s.regs.get k
  object : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48)
  request : Request t.mem d limit
  saved : Saved d s.regs t.mem
  aligned : Read imageBank t.mem (sp d) 8 0
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (sp d + 64)) 96 ∧ Writes m t.mem (physical (sp d)) 8
  writes : Writes s.mem t.mem (physical (sp d)) 160

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (limit : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a d limit⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Enter
