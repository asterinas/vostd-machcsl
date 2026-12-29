import M0.Memory.Allocator.Select
import M0.Runtime.Early.NamedBlocks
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
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [72]), (rv_pc% KA.allocatorInit [73])]
private def compareBase : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [86]), (rv_pc% KA.allocatorInit [87])]
private def raiseBase : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [87]), (rv_pc% KA.allocatorInit [88])]
private def compareHigh : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [88]), (rv_pc% KA.allocatorInit [97])]
private def takeHigh : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [97]), (rv_pc% KA.allocatorInit [102])]
def highLog : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [143]), (rv_pc% KA.allocatorInit [146])]

/-- Every possible visit is assembled from these blocks of the selected ELF. -/
def loopBlocks : Blocks :=
  [allocatorInit_at61,allocatorInit_at63,allocatorInit_at65,allocatorInit_at70,clip,
   allocatorInit_at73,allocatorInit_at74,allocatorInit_at80,allocatorInit_at84,
   compareBase,raiseBase,compareHigh,takeHigh]

def visit (whereAt : Side) (low high : Bool) : Blocks :=
  let lower := [allocatorInit_at73,allocatorInit_at74] ++ (if low then [allocatorInit_at80] else [])
  let upper := [compareHigh] ++ (if high then [takeHigh] else [])
  match whereAt with
  | .below => [allocatorInit_at65,allocatorInit_at70] ++ lower ++ [allocatorInit_at84]
  | .crossing => [allocatorInit_at65,allocatorInit_at70,clip] ++ lower ++
      [allocatorInit_at84,compareBase,raiseBase] ++ upper
  | .atCut => [allocatorInit_at65,allocatorInit_at84,compareBase,raiseBase] ++ upper
  | .above => [allocatorInit_at65,allocatorInit_at84,compareBase] ++ upper

def scan (p : Route) : Blocks :=
  [allocatorInit_at10,allocatorInit_at12,allocatorInit_at17,allocatorInit_at25,allocatorInit_at32,allocatorInit_at33,allocatorInit_at63,allocatorInit_at61,allocatorInit_at63] ++ visit .below true false ++ [allocatorInit_at61,allocatorInit_at63,allocatorInit_at61,allocatorInit_at63] ++
    visit p.mid true p.takeMid ++ [allocatorInit_at61,allocatorInit_at63,allocatorInit_at61,allocatorInit_at63] ++ visit p.tail false p.takeLast ++ [allocatorInit_at61]

def finish (high : Bool) : Blocks :=
  [allocatorInit_at102,allocatorInit_at109,allocatorInit_at142] ++ (if high then [highLog] else []) ++ [allocatorInit_at178]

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
