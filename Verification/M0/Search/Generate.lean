import M0.Certificates.Family.Queries.Piece
import Verification.M0.Image
import Verification.M0.DeviceTree
import Lean

/-! Propose reusable symbolic pieces from two sample executions. A proposal
contains no proof. The kernel checks each transition with unknown parameters
and the application checks every read and the entire incoming cut. -/
namespace M0.Runtime.Reloc.Pattern.SearchGen
open Lean MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family.Queries
open M0.Artifact (image)

deriving instance ToExpr for Axis
deriving instance ToExpr for Word
deriving instance ToExpr for Arg
deriving instance ToExpr for Fact
deriving instance ToExpr for ISA.Snapshot
deriving instance ToExpr for Load
deriving instance ToExpr for Probe
deriving instance ToExpr for Piece

/-- Build two sizing probes from the selected file. The CPU/core names
are normalized and the interrupt payloads are dummy bytes. These probes
are used only by the elaborator, never as launch inputs. -/
private def sizing (dt : File) (n : Nat) : Except String File := do
  let some x := names dt | throw "cannot locate CPU and cpu-map subtrees"
  let mapStart := 624 + 400 * x.cpus.length
  let trailing := mapStart + 28 + 32 * x.cores.length
  let irq₁ := trailing + 2576
  let irq₂ := irq₁ + 124 + Fdt.word dt irq₁
  let last := irq₂ + 8 + Fdt.word dt irq₂
  unless last ≤ dt.size do throw "truncated interrupt descriptors"
  let bytes := ByteArray.mk (Array.ofFn fun i : Fin dt.size => (dt.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[ (v >>> 24).toUInt8, (v >>> 16).toUInt8,
    (v >>> 8).toUInt8, v.toUInt8 ]
  let node (i : Nat) (size : Nat) (name : String) :=
    bytes.extract i (i+4) ++ name.toUTF8 ++ ByteArray.mk #[0,0,0] ++ bytes.extract (i+12) (i+size)
  let copies (part : ByteArray) := (List.replicate n part).foldl (· ++ ·) ByteArray.empty
  let extra := (n-1) * 464
  let irq := word (n*16) ++ word 267 ++ ByteArray.mk (Array.replicate (n*16) 0)
  let probe := bytes.extract 0 4 ++ word (4342+extra) ++ bytes.extract 8 12 ++
    word (3908+extra) ++ bytes.extract 16 36 ++ word (3852+extra) ++ bytes.extract 40 624 ++
    copies (node 624 400 "cpu@0") ++ bytes.extract mapStart (mapStart+28) ++
    copies (node (mapStart+28) 32 "core0") ++ bytes.extract trailing irq₁ ++ irq ++
    bytes.extract (irq₁+8+Fdt.word dt irq₁) irq₂ ++ irq ++ bytes.extract last dt.size
  return MachCSL.Binary.File.pack probe

private def probes : Except String (File × File) := do
  let some dt := M0.Inputs.tree | throw "select a device tree to propose search pieces"
  return (← sizing dt 1,← sizing dt 2)

private structure Sample where
  initial : Cut
  final : Cut
  reads : Array (Value × Load × Value)

private def sample [Stack.Window] (d : Data) (c : Cut) (skip n : Nat) :
    Except String Sample := do
  let mut pc := c.pc
  let mut t := c.model
  let mut start := c
  let mut logs := #[]
  for j in [:skip+n] do
    if j == skip then start := Cut.freeze pc t
    let some b := program.lookup pc | throw s!"unknown block {pc}"
    let some xs := b.sites | throw s!"missing sites at {pc}"
    for i in xs do
      let some (pf,q) := Reloc.act d pc (i.row.npc pc) t i.act | throw s!"stuck at {pc}"
      if j ≥ skip then
        if let .load op rd rs k := i.act then
          let some a := (t.regs.get rs).add (.lit (k.signExtend 64)) | throw "bad load"
          if (Reloc.fetch d [] op a).isSome then
            logs := logs.push (a,op,q.regs.get rd)
      t := q
      pc := pf
  return ⟨start,Cut.freeze pc t,logs⟩

private def exampleAt (s : String) (dt : File) (skip n : Nat) : Except String Sample :=
  match s with
  | "args" => @sample Stack.Window.initial (Reloc.Args.data image dt) (Reloc.Args.start dt) skip n
  | "reserve" => @sample Stack.Window.deep (Discover.data image dt) (Reserve.start dt) skip n
  | "initrd" => @sample Stack.Window.deep (Reserve.initData image dt) Reserve.initStart skip n
  | _ => .error s!"unknown search {s}"

/-- Heuristics for the sample pair. One extra CPU contributes 400 bytes
of CPU subtree, 32 of core and two 16-byte interrupt descriptors. -/
private def guess (mode : String) (x y : PAddr) : Except String Word := do
  let (axis,base) : Axis × PAddr ← match (y - x).toNat with
    | 0 => pure (.fixed,0)
    | 464 => pure (.names,2368)
    | 432 => pure (if mode == "bridge" || mode == "between" then .origin else .body,1064)
    | 400 => pure (if mode == "bridge" then .body else .outer,0)
    | 64 => pure (.remaining,0)
    | 32 => pure (if mode == "bridge" then .originalLen else
        if mode == "between" then .parentLen else .remaining,0)
    | 16 => pure (if mode == "between" then .remaining else .parentLen,0)
    | 448 => pure (if mode == "between" then .body else .origin,if mode == "between" then 3664 else 0)
    | _ => throw s!"unrecognized displacement {x} to {y}"
  return ⟨axis,x-base⟩

private def pair (mode : String) : Value → Value → Except String Arg
  | .ptr a,.ptr b => return .ptr (← guess mode a b)
  | .lit a,.lit b => return .lit (← guess mode a b)
  | .reg r,.reg s => if r == s then pure (.reg r) else .error "different registers"
  | _,_ => .error "different value kinds"

private def snapshot (mode : String) (x y : Cut) : Except String ISA.Snapshot := do
  let regs ← (x.regs.zip y.regs).mapM (fun (a,b) => pair mode a b)
  let cells ← (x.cells.zip y.cells).mapM fun (a,b) => do
    return Fact.mk a.pos a.width (← pair mode a.value b.value)
  return ⟨x.pc,regs,cells⟩

private def propose (name mode : String) (skip passes n : Nat) : Except String Piece := do
  let (dt1,dt2) ← probes
  let a ← exampleAt name dt1 skip n
  -- Each completed traversal in the second sample had one more CPU
  -- and one more core. At a bridge only the CPU loop has finished.
  let b ← exampleAt name dt2 (skip + passes * 1135 + if mode == "bridge" then 1050 else 0) n
  unless a.reads.size == b.reads.size do throw "different read counts"
  let mut buckets := Array.replicate 64 ([] : List Probe)
  for (u,op,v) in a.reads, (r,_,s) in b.reads do
    let q : Probe := ⟨← pair mode u r,op,← pair mode v s⟩
    let book : Footprint := ⟨ISA.index,buckets.toList⟩
    if (Probe.lookup book q.addr op).isNone then
      buckets := buckets.modify (ISA.index q.addr) (q :: ·)
  return ⟨← snapshot mode a.initial b.initial,← snapshot mode a.final b.final,buckets.toList⟩

elab "search_piece% " name:ident mode:ident skip:num passes:num n:num : term => do
  match propose name.getId.toString mode.getId.toString skip.getNat passes.getNat n.getNat with
  | .ok x => return toExpr x
  | .error e => throwError "{e}"

end M0.Runtime.Reloc.Pattern.SearchGen
