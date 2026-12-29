import Verification.M0.Search.Generate

namespace M0.FileChecks.Arguments
open M0.Runtime M0.Runtime.Reloc.Family.Queries M0.Runtime.Reloc.Pattern

set_option maxHeartbeats 192000000
set_option maxRecDepth 65536

def entry : Checked Stack.Window.whole argsWrite 2579 :=
  ⟨search_piece% args normal 0 0 2579,by kernel_rfl⟩

def bridge1 : Checked Stack.Window.whole argsWrite 114 :=
  ⟨search_piece% args bridge 3625 0 114,by kernel_rfl⟩

def toChosen : Checked Stack.Window.whole argsWrite 1364 :=
  ⟨search_piece% args normal 3820 1 1364,by kernel_rfl⟩

/-- The first lookup leaves two copies of the last result and a cursor
in the stack. The second lookup overwrites some of these slots. Only two
pointers survive to its first property. -/
private def captured (snap : ISA.Snapshot) (bridge : Bool) (initial final : Bool) : ISA.Snapshot :=
  let cells := snap.cells.map fun cell =>
    let value := match cell.pos - 0xc000 with
      | 3608 => Arg.ptr ⟨.priorRoom,0⟩
      | 3400 => .ptr ⟨.tail,0⟩
      | i =>
        if final then cell.value else
        match i with
        | 3632 | 3408 => .lit ⟨.payload,0⟩
        | 3624 => .ptr ⟨.tail,0⟩
        | 3616 => .lit ⟨.tailRoom,0⟩
        | 3440 => if initial then .lit ⟨.tailRoom,0⟩ else cell.value
        | 3432 => if initial then .ptr ⟨.priorRoom,0⟩ else cell.value
        | 3576 | 16144 => if bridge then .lit ⟨.originalLen,0⟩ else cell.value
        | 3536 => .lit ⟨if bridge then .outer else .origin,0⟩
        | 3528 => .ptr ⟨.parentLen,0⟩
        | _ => cell.value
    {cell with value}
  let regs := if initial then snap.regs.set 16 (.lit ⟨.prior,-(2^32-512)⟩) else snap.regs
  {snap with regs,cells}

private def restart (s : Piece) (bridge initial final : Bool) : Piece :=
  {s with
    initial := captured s.initial bridge initial false
    final := captured s.final bridge false final}

def resumeWrite (j : Nat) : Bool := argsWrite j &&
  let j := j - 0xc000
  ((2352 ≤ j && j < 2624) || (2632 ≤ j && j < 2960) || (2968 ≤ j && j < 3312) ||
   (3432 ≤ j && j < 3488) || (3496 ≤ j && j < 3504))

def resumed := restart (search_piece% args normal 5339 1 2581) false true false

/-- Re-enter the search without reading any of the caller's old stack.
The 126 resulting facts are the stores that survive the re-entry.
The caller retains its own untouched cells outside the write set. -/
def resume : Checked Stack.Window.whole resumeWrite 2581 :=
  ⟨{resumed with
      initial := {resumed.initial with
        cells := []
        regs := (resumed.initial.regs.set 16 (.reg 16)).set 17 (.reg 17)}
      final := {resumed.final with cells := resumed.final.cells.take 126}},by kernel_rfl⟩

def bridge2 : Checked Stack.Window.whole argsWrite 114 :=
  ⟨restart (search_piece% args bridge 8966 1 114) true false false,by kernel_rfl⟩

def finish : Checked Stack.Window.whole argsWrite 1365 :=
  ⟨restart (search_piece% args normal 9161 2 1365) false false true,by kernel_rfl⟩

def bridgeWrite (j : Nat) := argsWrite j &&
  let j := j - 0xc000
  ((2288 ≤ j && j < 2464) || (2472 ≤ j && j < 2496) || (2504 ≤ j && j < 2544) ||
   (3296 ≤ j && j < 3312))

/-- With zero properties the last key and value do not exist. Only
four stack slots are needed to enter the second core traversal. -/
def bridgeFrame : Checked Stack.Window.whole bridgeWrite 114 :=
  ⟨{bridge2.piece with
      initial := {bridge2.piece.initial with cells := bridge2.piece.initial.cells.take 4}
      final := {bridge2.piece.final with cells := bridge2.piece.final.cells.take 32}},by kernel_rfl⟩

end M0.FileChecks.Arguments
