import Verification.M0.Search.Generate

namespace M0.FileChecks.Reservations
open M0.Runtime M0.Runtime.Reloc.Family.Queries M0.Runtime.Reloc.Pattern

set_option maxHeartbeats 192000000
set_option maxRecDepth 65536

def entry : Checked Stack.Window.deep deepWrite 2763 :=
  ⟨search_piece% reserve normal 0 0 2763,by kernel_rfl⟩

def bridge1 : Checked Stack.Window.deep deepWrite 114 :=
  ⟨search_piece% reserve bridge 3809 0 114,by kernel_rfl⟩

def toChosen : Checked Stack.Window.deep deepWrite 1509 :=
  ⟨search_piece% reserve normal 4004 1 1509,by kernel_rfl⟩

/-- Save both caller frames. The length and address of the last
property in each node are independent of the node's name. -/
private def restart (s : Piece) : Piece :=
  -- The last CPU-map pointer survives both the chosen and SoC scans.
  -- It moves independently of the SoC when a chosen payload grows.
  let saved (c : Fact) := if c.pos == 26600 then {c with value := .ptr ⟨.priorRoom,12⟩} else c
  let cells := s.initial.cells.map fun c =>
    if c.pos == 26992 then {c with value := .lit ⟨.payload,0⟩}
    else if c.pos == 26984 then {c with value := .ptr ⟨.tail,0⟩}
    else if c.pos == 26976 || c.pos == 26880 then {c with value := .lit ⟨.tailRoom,0⟩}
    else if c.pos == 26792 then {c with value := .ptr ⟨.prior,0⟩}
    else if c.pos == 26800 || c.pos == 26896 then {c with value := .lit ⟨.originalLen,0⟩}
    else saved c
  {s with
    initial := {s.initial with cells}
    final := {s.final with cells := s.final.cells.map saved}}

/-- The two callers have different preserved frames. These snapshots
are only proposals for splitting a long list. The checked state on both
sides of every split includes the entire frame. -/
def firstFrame := (restart (search_piece% reserve normal 6048 1 1)).initial
def secondFrame := (restart (search_piece% reserve normal 11772 2 1)).initial

def resumeWrite (j : Nat) := deepWrite j &&
  ((26768 ≤ j && j < 27712) || (27776 ≤ j && j < 27784) || (27832 ≤ j && j < 27848))

def resumed := restart (search_piece% reserve normal 6066 1 2585)

/-- The second search needs only the two slots recording the root
cursor. The first device walk can have a different depth and last key.
Check exactly the writes that survive until the next CPU traversal. -/
def resume : Checked Stack.Window.deep resumeWrite 2585 :=
  ⟨{resumed with
      initial := {resumed.initial with cells := resumed.initial.cells.take 2}
      final := {resumed.final with cells := resumed.final.cells.take 119}},by kernel_rfl⟩

def bridge2 : Checked Stack.Window.deep deepWrite 114 :=
  ⟨search_piece% reserve bridge 9697 1 114,by kernel_rfl⟩

def toChosenAgain : Checked Stack.Window.deep deepWrite 1377 :=
  ⟨search_piece% reserve normal 9892 2 1377,by kernel_rfl⟩

end M0.FileChecks.Reservations
