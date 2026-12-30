import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Kspace.Table.DirectMap.Branch.Spec

/-! Resource-sensitive contract for the first attempt to populate
the direct map. Both the root and the cached pages are returned,
including when the request encounters an existing child. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Initial
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable {s t u : State} {a child limit : PAddr} {d : Nat} {b : BootConfig}
    {out : Output}

def rows := (Enter.rows ++ Check.rows) ++ Branch.rows

structure Ready (s : State) (b : BootConfig) (a child limit : PAddr) (d : Nat) (out : Output) :
    Prop where
  call : Enter.Ready s (Cursor.Find.chosen a limit child) d limit
  frame : Slot.Frame b (Cursor.Find.chosen a limit child)
  lookup : Check.Lookup b a child out limit

def Post (s t : State) (a child limit : PAddr) (d : Nat) : Prop :=
  ∃ u v, Enter.Post s u (Cursor.Find.chosen a limit child) d limit ∧ Check.Post u v limit ∧
    Branch.Post v t limit (Enter.sp d) (Stack.addr d + 48) (Stack.addr d + 208)

theorem Post.object (h : Post s t a child limit d) :
    Cursor.New.Return.Object t.mem (Cursor.Find.chosen a limit child) limit d (Stack.addr d + 48) := by
  obtain ⟨_,_,enter,test,done⟩ := h
  rw [done.mem,test.mem]
  exact enter.object

theorem Post.request (h : Post s t a child limit d) : Enter.Request t.mem d limit := by
  obtain ⟨_,_,enter,test,done⟩ := h
  rw [done.mem,test.mem]
  exact enter.request

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (real : BootImage) (s : State) (a child limit : PAddr) (d : Nat)
    (out : Output) : Binary.Contract GF where
  entry := DirectMap.exitPC
  exitPC := Branch.target limit
  code := rows
  pre := iprop(s.own cpu ∗ Cursor.Dfs.Root.owned real a out)
  post := iprop% ∃ t : State, ⌜Post s t a child limit d⌝ ∗ t.own cpu ∗ Cursor.Dfs.Root.owned real a out

end M0.Runtime.Kspace.Table.DirectMap.Initial
