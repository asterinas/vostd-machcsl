import M0.Certificates.Checks.Sweep
import M0.Certificates.Checks.Topology

/-! Extract candidate cursor positions, names and lengths from the FDT.
All predictions are checked at use sites against the linked program. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL Pattern.Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- An absolute pointer into the file, with the proposed bytes
up to the terminator. Neither field is trusted by the execution proof. -/
structure Key where
  pos : Nat
  bytes : Fdt.Name
  deriving Inhabited

/-- Predict the number of linked blocks needed by the ASCII fast
path. Each pair of aligned loads checks sixteen bytes. The machine
proof checks the prediction, including the short unaligned case. -/
def asciiBlocks (n r : Nat) : Nat :=
  let lead := (8-r)%8
  if n ≤ lead then 5 + 3*n else 11 + 2*n + lead - 30*((n-lead)/16)

def Key.blocks (k : Key) := 3 + (4 + (2*k.bytes.length+1)) + asciiBlocks k.bytes.length (k.pos%8) + 5
def prefixBlocks (xs : List Key) := (xs.map (fun k => k.blocks + 4)).sum
def irq (pos : Nat) : Key := ⟨pos,Fdt.ascii "interrupts-extended"⟩

/-- A property name belongs to the strings block. The associated slice
is in the structure block. The final slice survives into a second search. -/
structure PropertyInfo where
  key : Key
  value : Fdt.Field
  deriving Inhabited

structure Sibling where
  label : Key
  fields : List PropertyInfo
  deriving Inhabited

/-- Alignment and length determine the UTF-8 path in the node name. -/
def Sibling.transition (s : Sibling) :=
  let n := s.label.bytes.length
  17 + 2*n + asciiBlocks n (s.label.pos%8)

/-- At descent the parent has already consumed BEGIN_NODE. On a
sibling transition the four blocks for this token are still needed. -/
def Sibling.enter (s : Sibling) (descend : Bool) :=
  s.transition - (if descend then 4 else 0)

def siblingBlocks : Bool → List Sibling → Nat
  | _, [] => 0
  | descend, s::xs =>
    s.enter descend + prefixBlocks (s.fields.map PropertyInfo.key) + siblingBlocks false xs

/-- A preorder visit. The number of closing tokens distinguishes a
sibling from the next child of an ancestor. No depth is trusted. -/
structure Visit where
  node : Sibling
  depth : Nat
  descend : Bool
  closes : Nat
  deriving Inhabited

structure Positions where
  mapStart : Nat
  mapEnd : Nat
  devices : List Visit
  chosen : List PropertyInfo
  following : List Visit

/-- The batched sibling proof is useful when a single bus at the root
has only leaf children. Other forests can use the ordinary visit plan. -/
def Positions.flat (p : Positions) : Bool :=
  match p.following with
  | [] => false
  | top::xs =>
    top.node.label.bytes == Fdt.ascii "soc" && !top.node.fields.isEmpty && !xs.isEmpty &&
      xs.all (fun x => x.depth == 1 && !x.node.fields.isEmpty)

def Positions.parent (p : Positions) : Sibling := (p.following.headD default).node
def Positions.propStart (p : Positions) :=
  Fdt.align4 (p.parent.label.pos + p.parent.label.bytes.length + 1)
def Positions.fields (p : Positions) := p.parent.fields
def Positions.siblings (p : Positions) := p.following.tail.map Visit.node

def Positions.last? (p : Positions) : Option PropertyInfo :=
  ((p.siblings.getLast?.map (·.fields)).getD p.fields).getLast?

/-- The parent properties end at the first child's opening token.
The final 18 blocks close the containing nodes and exit the walk. -/
def Positions.suffixBlocks (p : Positions) :=
  prefixBlocks (p.fields.map (·.key)) + siblingBlocks true p.siblings + 18

/-- A pass visits each CPU and each core in file order. -/
structure Names where
  cpus : List Pattern.Form
  cores : List Pattern.Form
  positions : Option Positions

def Names.suffixBlocks (x : Names) := (x.positions.map Positions.suffixBlocks).getD 0

/-- Which comparison is live when walking from /cpus to /chosen.
The two reservation passes have different caller frames. -/
inductive RootPass where
  | chosen | memory | reserved

def RootPass.width : RootPass → Nat
  | .chosen => 6 | .memory => 15 | .reserved => 7

def RootPass.base : RootPass → Nat
  | .chosen => 84 | .memory => 120 | .reserved => 88

/-- The binary checks the full node name and then the portion up to
the first '@'. Predict the common failed comparisons. The execution
check must still establish the exact result on the real characters. -/
def Sibling.rootEntry (s : Sibling) (pass : RootPass) : Nat :=
  let n := s.label.bytes.length
  let stem := (s.label.bytes.takeWhile (· != 64)).length
  pass.base + 2 * (2*n + asciiBlocks n (s.label.pos%8)) + 2*stem +
    (if stem < n then 8 else 0) + (if n == pass.width then 4 else 0) +
    (if stem == pass.width then 5 else 0)

/-- The first property follows a name lookup. A node with no
properties goes straight to the next token and skips one block. -/
def Visit.enter (v : Visit) (pass : RootPass) :=
  let n := if v.depth == 0 then v.node.rootEntry pass - 4 else v.node.enter v.descend
  n - if v.node.fields.isEmpty then 1 else 0

/-- Each extra closing token returns through one more iterator. When
the entire root child is complete the outer lookup resumes. -/
def Visit.leave (v : Visit) :=
  5 * (v.closes-1) + (if v.depth < v.closes then 4 else 0)

def Visit.blocks (v : Visit) (pass : RootPass) :=
  v.enter pass + prefixBlocks (v.node.fields.map PropertyInfo.key) + v.leave

def Names.devices (x : Names) := (x.positions.map (·.devices)).getD []
def Names.following (x : Names) := (x.positions.map (·.following)).getD []
def Names.flat (x : Names) := x.positions.any Positions.flat

def Names.rootBlocks (x : Names) (pass : RootPass) :=
  (x.devices.map (·.blocks pass)).sum

def afterPass (second : Bool) : RootPass := if second then .reserved else .memory

/-- After the last chosen property, four blocks reach the next root
token. Nine blocks at the end start the next lookup or return. -/
def Names.afterBlocks (x : Names) (second : Bool) :=
  if x.flat then (if second then 134 else 166) + x.suffixBlocks
  else 4 + (x.following.map (·.blocks (afterPass second))).sum + 9

def Names.chosen (x : Names) : List Key :=
  ((x.positions.map (·.chosen)).getD []).map PropertyInfo.key

/-- An empty /chosen exits at the END_NODE test. Both scans skip
the block entering the property iterator. -/
def Names.chosenTail (x : Names) (second : Bool) :=
  (if second then 174 else 206) - (if x.chosen.isEmpty then 1 else 0)

/-- The first argument lookup compares each eight-byte name with
"bootargs". A failed short comparison takes five extra blocks. All
predictions, including comparison costs, are checked by the caller. -/
def Key.compareExtra (key : Key) (first : Bool) : Nat :=
  if first && key.bytes.length == 8 then 5 else 0

def lookupBlocks (first : Bool) : List Key → Nat
  | [] => 0
  | k::ks =>
    1 + (3 + (4 + (2*k.bytes.length+1))) + (asciiBlocks k.bytes.length (k.pos%8) + 13 +
      k.compareExtra first) + lookupBlocks first ks

/-- The FDT parser records properties in reverse order. The parent
cursor points at the first property header. The child list starts
after the last padded property. The search proof checks both cursors. -/
def cursors (dt : File) : Option (Nat × Nat) := do
  let t ← Fdt.parse dt
  let (_,first) ← t.cpus.props.getLast?
  let (_,last) ← t.cpus.props.head?
  let start := Fdt.word dt 8
  return (first.off - 12 - start, Fdt.align4 (last.off + last.len) - start)

def parent (dt : File) := ((cursors dt).getD (0,0)).1
def firstChild (dt : File) := ((cursors dt).getD (0,0)).2

/-- Skip a subtree, including nested interrupt controllers. The result
is a proposed cursor. A malformed or truncated subtree gives no proposal. -/
def skip (dt : File) (stop pos depth : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => do
    guard (pos+4 ≤ stop)
    match Fdt.word dt pos with
    | 1 =>
      let name ← Fdt.cstr dt (pos+4) (stop-(pos+4))
      skip dt stop (Fdt.align4 (pos+5+name.length)) (depth+1) fuel
    | 2 =>
      if depth == 1 then return pos+4
      guard (depth > 1)
      skip dt stop (pos+4) (depth-1) fuel
    | 3 =>
      guard (depth > 0 && pos+12 ≤ stop)
      skip dt stop (Fdt.align4 (pos+12+Fdt.word dt (pos+4))) depth fuel
    | 4 => skip dt stop (pos+4) depth fuel
    | _ => none

def nextChild (dt : File) (pos : Nat) : Nat :=
  let start := Fdt.word dt 8
  let len := Fdt.word dt 36
  ((skip dt (start+len) (start+pos) 0 ((len-pos)/4)).getD 0) - start

/-- Find the point where the linked search can switch to its property
loop. Walk tokens so a payload cannot act as a fake node header. -/
private def findStart (target : String) (dt : File) (h : Fdt.Header) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => do
    guard (pos+4 ≤ h.stop)
    match Fdt.word dt pos with
    | 1 =>
      let name ← Fdt.cstr dt (pos+4) (h.stop-(pos+4))
      let atProps := Fdt.align4 (pos+5+name.length)
      if (Fdt.Node.mk name []).named target then return atProps
      findStart target dt h atProps fuel
    | 2 | 4 => findStart target dt h (pos+4) fuel
    | 3 =>
      guard (pos+12 ≤ h.stop)
      findStart target dt h (Fdt.align4 (pos+12+Fdt.word dt (pos+4))) fuel
    | _ => none

/-- Read the properties up to the next child or closing token. -/
private def properties (dt : File) (h : Fdt.Header) (pos : Nat) (acc : List PropertyInfo) :
    Nat → Option (Nat × List PropertyInfo)
  | 0 => none
  | fuel+1 => do
    guard (pos+4 ≤ h.stop)
    match Fdt.word dt pos with
    | 1 | 2 => return (pos,acc.reverse)
    | 3 =>
      guard (pos+12 ≤ h.stop)
      let key := h.strings + Fdt.word dt (pos+8)
      guard (key < h.stringsEnd)
      let name ← Fdt.cstr dt key (h.stringsEnd-key)
      let len := Fdt.word dt (pos+4)
      let following := Fdt.align4 (pos+12+len)
      properties dt h following (⟨⟨key,name⟩,⟨pos+12,len⟩⟩::acc) fuel
    | _ => none

private def closing (dt : File) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if Fdt.word dt pos == 2 then 1 + closing dt (pos+4) n else 0

/-- Follow opening tokens, property lists and matching closing tokens
until the next required root position. A new node may have any number
of children, including zero. Each recursive step consumes an opening. -/
private def visitsTo (dt : File) (h : Fdt.Header) (limit pos depth : Nat)
    (descend : Bool) (acc : List Visit) : Nat → Option (List Visit)
  | 0 => none
  | fuel+1 => do
    if pos == limit then
      guard (depth == 0)
      return acc.reverse
    guard (pos+4 ≤ limit && limit ≤ h.stop && Fdt.word dt pos == 1)
    let name ← Fdt.cstr dt (pos+4) (limit-(pos+4))
    let atProps := Fdt.align4 (pos+5+name.length)
    let (following,fields) ← properties dt h atProps [] ((h.stop-atProps)/4)
    let n := closing dt following (depth+1)
    let v : Visit := ⟨⟨⟨pos+4,name⟩,fields⟩,depth,descend,n⟩
    visitsTo dt h limit (following+4*n) (depth+1-n) (n == 0) (v::acc) fuel

def positions (dt : File) (topology : Nat) : Option Positions := do
  let h ← Fdt.header dt
  let mapStart := h.start + topology
  let mapEnd ← skip dt h.stop mapStart 0 ((h.stop-mapStart)/4)
  let beginChosen ← findStart "chosen" dt h mapEnd ((h.stop-mapEnd)/4)
  let devices ← visitsTo dt h (beginChosen-12) (mapEnd+4) 0 false [] ((h.stop-mapEnd)/4)
  let (endChosen,chosen) ← properties dt h beginChosen [] ((h.stop-beginChosen)/4)
  guard (Fdt.word dt endChosen == 2)
  let rest ← visitsTo dt h (h.stop-8) (endChosen+4) 0 false [] ((h.stop-endChosen)/4)
  return ⟨mapStart,mapEnd,devices,chosen,rest⟩

def names (dt : File) : Option Names := do
  let tree ← Fdt.parse dt
  let cpus ← (tree.children.filter (·.named "cpu")).mapM
    (fun node => Pattern.Form.ofLength node.name.length)
  let topology := cpus.foldl (fun pos _ => nextChild dt pos) (firstChild dt)
  let cores := Pattern.Topology.plan dt ⟨parent dt,topology,0,7,0⟩
  guard (!cpus.isEmpty && !cores.isEmpty)
  return ⟨cpus,cores,positions dt topology⟩

end M0.Runtime.Reloc.Family.Queries
