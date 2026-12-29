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

deriving instance ToExpr for RootField
deriving instance ToExpr for Axis
deriving instance ToExpr for Word
deriving instance ToExpr for Arg
deriving instance ToExpr for Fact
deriving instance ToExpr for ISA.Snapshot
deriving instance ToExpr for Load
deriving instance ToExpr for Probe
deriving instance ToExpr for Piece

/-- Build two sizing probes from the selected file. The CPU/core names
are normalized and the chosen and device payloads are dummy bytes. These probes
are used only by the elaborator, never as launch inputs. -/
private def sizing (dt : File) (n : Nat) : Except String File := do
  let some x := names dt | throw "cannot locate CPU and cpu-map subtrees"
  let some loc := x.positions | throw "cannot locate SoC properties"
  let mapStart := loc.mapStart
  let bytes := ByteArray.mk (Array.ofFn fun i : Fin dt.size => (dt.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[ (v >>> 24).toUInt8, (v >>> 16).toUInt8,
    (v >>> 8).toUInt8, v.toUInt8 ]
  let node (i : Nat) (size : Nat) (name : String) :=
    bytes.extract i (i+4) ++ name.toUTF8 ++ ByteArray.mk #[0,0,0] ++ bytes.extract (i+12) (i+size)
  let copies (part : ByteArray) := (List.replicate n part).foldl (· ++ ·) ByteArray.empty
  -- Only the probes have a 400-byte CPU. Source trees can use
  -- different compatible strings in each nested interrupt controller.
  let start := Fdt.word dt 8
  let firstCPU := start + firstChild dt
  let cpuEnd := controllerEnd dt firstCPU
  let cpu := node firstCPU 352 "cpu@0" ++ word 15 ++ word 6 ++ "riscv,cpu-intc".toUTF8 ++
    ByteArray.mk #[0,0] ++ bytes.extract (cpuEnd-24) cpuEnd
  -- Distinct growth at each header lets the two executions distinguish
  -- the origin of every saved pointer and remaining length.
  let grow (amount : Nat) := (n-1) * amount
  let extra := grow (464+40+48+56+72+80)
  let roots := rootCursors dt
  let after (f : RootField) (span : Nat) :=
    let first := (roots f).shift + f.stop
    bytes.extract first (first+span)
  -- Normalize the variable suffix to one large property at the
  -- parent and one leaf. Preserve the reference cursor distances.
  let field (size key : Nat) :=
    word 3 ++ word size ++ word key ++ ByteArray.mk (Array.replicate (Fdt.align4 size) 0)
  let opening (name : String) := word 1 ++ name.toUTF8 ++
    ByteArray.mk (Array.replicate (Fdt.align4 (name.utf8ByteSize+1)-name.utf8ByteSize) 0)
  -- The cached root walk is only an optimization. Its probes are
  -- independent of which optional devices occur in the input.
  let devices := opening "pmu" ++ field 60 88 ++ field 10 6 ++ word 2 ++
    opening "fw-cfg@10100000" ++ field 0 75 ++ field 16 60 ++ field 17 6 ++ word 2 ++
    opening "flash@20000000" ++ field 4 64 ++ field 32 60 ++ field 10 6 ++ word 2
  let strings := Fdt.word dt 12
  let chosen := word 3 ++ word 21 ++ word 422 ++ ByteArray.mk (Array.replicate 24 0) ++ field 32 51
  let parent := field (2280+(n-1)*32) 60
  let nodeName := word 1 ++ "clint@2000000".toUTF8 ++ ByteArray.mk #[0,0,0]
  -- Move the last payload independently of the strings block.
  -- Both probes leave the same space for these two properties.
  let swap := (n-1)*8
  let suffix := field (16-swap) 60 ++ word 3 ++ word (27+swap) ++ word 6 ++
    ByteArray.mk (Array.replicate (28+swap) 0)
  -- Separate all three header quantities. The two probes have
  -- different structure sizes, strings lengths and trailing space.
  let namesExtra := (n-1)*13
  let slack := (n-1)*5
  -- Vary the structure offset independently of its length. The two
  -- probes use the same reservation terminator before any padding.
  let shift := (n-1)*128
  let probe := bytes.extract 0 4 ++ word (4342+shift+extra+namesExtra+slack) ++ word (56+shift) ++
    word (3908+shift+extra) ++ bytes.extract 16 32 ++ word (434+namesExtra) ++
    word (3852+extra) ++ bytes.extract 40 56 ++ ByteArray.mk (Array.replicate shift 0) ++
    bytes.extract start (start+40) ++ field (13+grow 40) 6 ++ field (18+grow 48) 0 ++
    after .model 64 ++ field (16+grow 56) 6 ++
    after .poweroff 64 ++ field (14+grow 72) 6 ++
    after .reboot 108 ++ field (25+grow 80) 6 ++ after .platform 136 ++
    copies cpu ++ bytes.extract mapStart (mapStart+28) ++
    copies (node (mapStart+28) 32 "core0") ++ word 2 ++ word 2 ++ word 2 ++
    devices ++ opening "chosen" ++ chosen ++ word 2 ++ opening "soc" ++
    parent ++ nodeName ++ suffix ++ word 2 ++ word 2 ++ word 2 ++ word 9 ++
    bytes.extract strings (strings+434) ++
    ByteArray.mk (Array.replicate (namesExtra+slack) 0)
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
  | "args" => @sample Stack.Window.whole (Reloc.Args.data image dt) (Reloc.Args.start dt) skip n
  | "reserve" => @sample Stack.Window.deep (Discover.data image dt) (Reserve.start dt) skip n
  | "initrd" => @sample Stack.Window.deep (Reserve.initData image dt) Reserve.initStart skip n
  | _ => .error s!"unknown search {s}"

/-- Heuristics for the sample pair. One extra CPU contributes 400 bytes
of CPU subtree, 32 of core and 8 + 24 of padded interrupt data. -/
private def guess (mode : String) (x y : PAddr) : Except String Word := do
  let (axis,base) : Axis × PAddr ← match (y - x).toNat with
    | 0 => pure (.fixed,0)
    | 128 => pure (.structOffset,0)
    | 40 => pure (.fieldBytes .compatible,13)
    | 48 => pure (.fieldBytes .model,18)
    | 56 => pure (.fieldBytes .poweroff,16)
    | 72 => pure (.fieldBytes .reboot,14)
    | 80 => pure (.fieldBytes .platform,25)
    | 168 => pure (.afterField .compatible,16)
    | 216 => pure (.afterField .model,32)
    | 272 => pure (.afterField .poweroff,48)
    | 344 => pure (.afterField .reboot,64)
    | 424 => pure (.afterField .platform,88)
    | 720 => pure (.roomAfter .compatible,2872)
    | 672 => pure (.roomAfter .model,2856)
    | 616 => pure (.roomAfter .poweroff,2840)
    | 544 => pure (.roomAfter .reboot,2824)
    | 464 => pure (.roomAfter .platform,2800)
    | 760 => pure (.extent,2888)
    | 888 => pure (.names,2888)
    | 901 => pure (.stringsEnd,2888)
    | 906 => pure (.fileSize,2888)
    | 13 => pure (.stringBytes,0)
    | 18446744073709551603 => pure (.negativeBytes,2^32-512)
    | 856 => pure (if mode == "bridge" then .origin else .body,1064)
    | 824 => pure (if mode == "bridge" then .body else .outer,104)
    -- The bridge observes the end of the CPU map. Its lower bound
    -- includes only the closing tokens and a short chosen node.
    | 64 => pure (.remaining,if mode == "bridge" then 2780 else 2380)
    | 32 => pure (if mode == "bridge" then (.originalLen,2780) else (.remaining,2380))
    | 8 => pure (.parentLen,27)
    | 880 => pure (if mode == "bridge" then .parentLen else .origin,3864)
    | _ => throw s!"unrecognized displacement {x} to {y}"
  return ⟨axis,x-base⟩

private def pair (mode : String) : Value → Value → Except String Arg
  | .ptr a,.ptr b => do
    -- The mmu-type slice in the last CPU survives until cpu-map.
    if mode == "bridge" && a == 624+280 && b == 1024+128+296+280 then return .ptr ⟨.prior,280⟩
    return .ptr (← guess mode a b)
  | .lit a,.lit b => return .lit (← guess mode a b)
  | .reg r,.reg s => if r == s then pure (.reg r) else .error "different registers"
  | _,_ => .error "different value kinds"

private def snapshot (mode : String) (x y : Cut) : Except String ISA.Snapshot := do
  let regs ← (x.regs.zip y.regs).mapM (fun (a,b) => pair mode a b)
  let cells ← (x.cells.zip y.cells).mapM fun (a,b) => do
    return Fact.mk a.pos a.width (← pair mode a.value b.value)
  return ⟨x.pc,regs,cells⟩

/-- The first and repeated root scans use different stack windows.
The proposed split must reach the real property reader and satisfy
its entire input contract. -/
private def rootHeaders (name : String) (skip : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match name,skip with
  | "args",0 => some (0xc000+3664,235,390,407,637)
  | "args",5339 => some (0xc000+3296,237,390,407,637)
  | "initrd",0 => some (27504,239,390,407,637)
  | "reserve",0 => some (27712,249,426,434,673)
  | "reserve",6066 => some (27832,235,394,402,641)
  | _,_ => none

private def propose (name mode : String) (skip passes n : Nat) : Except String Piece := do
  let (dt1,dt2) ← probes
  let a ← exampleAt name dt1 skip n
  -- Each completed traversal in the second sample had one more CPU
  -- and one more core. At a bridge only the CPU loop has finished.
  let b ← exampleAt name dt2 (skip + passes * 1135 + if mode == "bridge" then 1050 else 0) n
  unless a.reads.size == b.reads.size do throw "different read counts"
  let header := rootHeaders name skip
  let mut buckets := Array.replicate 64 ([] : List Probe)
  for (u,op,v) in a.reads, (r,_,s) in b.reads do
    -- The header proof checks all eight bytes, including multi-byte
    -- property lengths which are absent from the sizing inputs.
    if let .ptr i := u then
      if header.isSome && [96,124,220,312,448].any
          (fun start => start+4 ≤ i.toNat && i.toNat < start+12) then continue
    let addr ← pair mode u r
    let value ← match u with
      | .ptr i =>
        if 503 ≤ i.toNat && i.toNat < 511 then
          pure (Arg.lit ⟨.unitByte (i.toNat-503),1⟩)
        else pair mode v s
      | _ => pair mode v s
    let q : Probe := ⟨addr,op,value⟩
    let book : Footprint := ⟨ISA.index,buckets.toList⟩
    if (Probe.lookup book q.addr op).isNone then
      buckets := buckets.modify (ISA.index q.addr) (q :: ·)
  return ⟨← snapshot mode a.initial b.initial,← snapshot mode a.final b.final,buckets.toList,header⟩

elab "search_piece% " name:ident mode:ident skip:num passes:num n:num : term => do
  match propose name.getId.toString mode.getId.toString skip.getNat passes.getNat n.getNat with
  | .ok x => return toExpr x
  | .error e => throwError "{e}"

end M0.Runtime.Reloc.Pattern.SearchGen
