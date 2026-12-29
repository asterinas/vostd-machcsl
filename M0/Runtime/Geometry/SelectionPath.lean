import M0.Memory.Allocator.Select
import M0.Runtime.Geometry.Conditions
import M0.Runtime.Pools

/-! The allocator visits three usable records in the normalized table.
The image is low. The middle and final records may meet or cross the
4 GiB boundary, and either may win the high-range comparison. -/

namespace M0.Runtime.Geometry
open M0.Regions.Normalize

def Prefer (l : RegionLayout) : Prop :=
  l.kernelEnd < 2^32 ∧
  l.kernelStart - l.ram.base < min l.dtbStart (2^32) - l.kernelEnd ∧
  min l.ram.limit (2^32) - l.dtbEnd ≤ min l.dtbStart (2^32) - l.kernelEnd

def lowBytes (x : Region) := min x.stop (2^32) - x.start.toNat

end M0.Runtime.Geometry

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Early M0.Regions.Normalize
open M0.Allocator.Sites

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

inductive Side where
  | below | crossing | atCut | above

/-- Separate equality at all three endpoints because the actual branch
instructions use both strict and non-strict comparisons. -/
inductive Route where
  | below | limitAt | crossing | endAt | straddle | startAt | middle | last

def route (l : RegionLayout) : Route :=
  if l.ram.limit < 2^32 then .below
  else if l.ram.limit = 2^32 then .limitAt
  else if l.dtbEnd < 2^32 then .crossing
  else if l.dtbEnd = 2^32 then .endAt
  else if l.dtbStart < 2^32 then .straddle
  else if l.dtbStart = 2^32 then .startAt
  else if Pools.middleBytes l < Pools.lastBytes l then .last else .middle

def Route.mid : Route → Side
  | .startAt | .middle | .last => .crossing
  | _ => .below

def Route.tail : Route → Side
  | .below => .below
  | .limitAt | .crossing => .crossing
  | .endAt => .atCut
  | _ => .above

def Route.takeMid : Route → Bool
  | .middle | .last => true
  | _ => false

def Route.takeLast : Route → Bool
  | .below | .limitAt | .middle => false
  | _ => true

def Route.hasHigh : Route → Bool
  | .below | .limitAt => false
  | _ => true

private def clip : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0xce, KA.allocatorInit + 0xd0]
private def compareBase : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0xfa, KA.allocatorInit + 0xfe]
private def raiseBase : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0xfe, KA.allocatorInit + 0x100]
private def compareHigh : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0x100, KA.allocatorInit + 0x120]
private def takeHigh : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0x120, KA.allocatorInit + 0x12a]
def highLog : List Site :=
  rv_sites% KA.initSnapshot [KA.allocatorInit + 0x19e, KA.allocatorInit + 0x1a8]

/-- Every possible visit is assembled from these blocks of the selected ELF. -/
def loopBlocks : Blocks :=
  [b7,b6,b8,b9,clip,b10,b11,b12,b13,compareBase,raiseBase,compareHigh,takeHigh]

def visitIndices (whereAt : Side) (low high : Bool) : List Nat :=
  let lower := [5,6] ++ (if low then [7] else [])
  let upper := [11] ++ (if high then [12] else [])
  match whereAt with
  | .below => [2,3] ++ lower ++ [8]
  | .crossing => [2,3,4] ++ lower ++ [8,9,10] ++ upper
  | .atCut => [2,8,9,10] ++ upper
  | .above => [2,8,9] ++ upper

def visit (whereAt : Side) (low high : Bool) : Blocks :=
  (visitIndices whereAt low high).map fun i => (loopBlocks[i]?).getD []

def scan (p : Route) : Blocks :=
  [b0,b1,b2,b3,b4,b5,b6,b7,b6] ++ visit .below true false ++ [b7,b6,b7,b6] ++
    visit p.mid true p.takeMid ++ [b7,b6,b7,b6] ++ visit p.tail false p.takeLast ++ [b7]

def finish (high : Bool) : Blocks :=
  [b14,b15,b16] ++ (if high then [highLog] else []) ++ [b17]

def sites (p : Route) := (scan p).flatten ++ (finish p.hasHigh).flatten
def entries (p : Route) := (scan p ++ finish p.hasHigh).filterMap fun xs => xs.head?.map Site.pc

theorem keepsGP (p : Route) : Early.keeps 3 (sites p) = true := by
  cases p <;> decide +kernel

/-- Include the call pair, atomic lock acquisition, logger and CPU
enumeration prologue. The scan and log branch counts depend on layout. -/
def callBlocks (b : BootConfig) := 2 + ((entries (route (layoutFor b))).length + 1)
/-- Nine command-line blocks, two for the level lookup and call, three
for the successful set_logger exchange and return. -/
def commandBlocks : Nat := 9
def loggerBlocks : Nat := commandBlocks + 2 + 3
def toCpus (b : BootConfig) := callBlocks b + loggerBlocks + 3

end M0.Runtime.Geometry.Selection
