import M0.Safety.Placement
import M0.Safety.Universal
import M0.Certificates.Family.Reuse
import M0.Certificates.Family.Choices.Launch
import M0.Certificates.Family.Queries.Property.Name
import M0.Runtime.Necessary
import M0.Certificates.Checks.ISA.Advance
import M0.DeviceTree.CPU.Processor

/-! Small regressions for the boundary between byte certificates,
relocatable execution and the real machine state. -/

namespace Tests.Reloc
open MachCSL M0 M0.Early M0.Runtime.Reloc

section
open M0.Runtime.Input.Tail

-- A published hart word lies between the list ID and the CPU count.
-- Either order fits, including when the logger directly adjoins a counter.
private def vacant : FreeRAM := ⟨fun _ => True,fun _ _ => true,fun _ _ _ _ => trivial⟩
private def published := vacant.takeRange 0x20 4

example : published.slotsOK (globalSlots 0x10 0x24 0x00) = true ∧
    published.slotsOK (globalSlots 0x28 0x10 0x00) = true ∧
    (published.takeSlots (globalSlots 0x10 0x24 0x00)).allows 0x18 8 = true := by decide +kernel

-- Existing ownership and a collision within the proposal are both rejected.
example : published.slotsOK (globalSlots 0x20 0x10 0x00) = false ∧
    published.slotsOK (globalSlots 0x10 0x14 0x00) = false := by decide +kernel

end

section
open M0.Runtime Family.FromFile

-- Reconstructing a certificate for the original DTB has no layout premise.
example {img : Image} {dt : File} (ok : Ready img dt) :
    Reloc.Certificate img dt (harts dt) := ok.certificate.forSource

-- Where transport is available, it produces exactly the same witness.
example {img : Image} {dt : File} (ok : Ready img dt) (reuse : Reusable dt) :
    (ok.template reuse).instantiate (ok.template reuse).self = ok.certificate.forSource := rfl

-- Pin both contracts to the original execution, result and copy obligations.
variable [Board] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (img : Image) (dt : File) (fw : Nat)

example (a : Reset.Args) :
    ResetSafety (GF := GF) img dt fw a ↔
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap + Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  Iff.rfl

example (pa : PAddr) (hid : Nat) :
    SupervisorSafety (GF := GF) img dt pa fw hid ↔
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap + Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  Iff.rfl

end

example : Value.sub (.ptr 24) (.ptr 7) = some (.lit 17) := by decide
example : Value.add (.ptr 1) (.ptr 2) = none := by decide
example : Value.band (.ptr 15) (.lit (-8)) = some (.ptr 8) := by decide
-- Eight-byte alignment alone does not justify a stronger mask.
example : Value.band (.ptr 15) (.lit (-16)) = none := by decide

-- The iterator proof can compare offsets in one slice. Independent
-- slices with overlapping ranges or a possible wrap need a new check.
example : Pattern.Word.cmp ⟨.body,4⟩ ⟨.body,400⟩ = some .lt := by decide
example : Pattern.Word.cmp ⟨.body,4⟩ ⟨.names,400⟩ = none := by decide
example : Pattern.Word.cmp ⟨.body,4⟩ ⟨.body,-1⟩ = none := by decide
example : (Pattern.parameters ⟨0,[]⟩ 624 5296 4164 47 0 0 576 4724).isSome = true := by decide
example : (Pattern.parameters ⟨0,[]⟩ 628 5296 4164 47 0 0 576 4724).isSome = false := by decide
example : (Pattern.parameters ⟨0,[]⟩ 624 5300 4164 47 0 0 576 4724).isSome = false := by decide

-- Each name must terminate in the proposed position.
example : Pattern.Probe.find .one (.ptr ⟨.body,9⟩) .lbu =
    some (.literal 0) := by kernel_rfl
example : Pattern.Probe.find .two (.ptr ⟨.body,9⟩) .lbu =
    some (.lit ⟨.second,1⟩) := by kernel_rfl
example : Pattern.Probe.find .three (.ptr ⟨.body,10⟩) .lb =
    some (.lit ⟨.third,1⟩) := by kernel_rfl
example : Pattern.Probe.find .three (.ptr ⟨.body,11⟩) .lbu =
    some (.literal 0) := by kernel_rfl

-- A map starts with a nested cluster. Suffixes change instruction
-- counts, while every complete core still advances by 32 bytes.
example : Pattern.Topology.total true [.one,.two,.three] = 455 := by kernel_rfl
example : Pattern.Topology.total false [.three] = 104 := by kernel_rfl
example : Pattern.Arg.band (.ptr (Pattern.Word.val 167)) (.literal (-8)) =
    some (.ptr (Pattern.Word.val 160)) := by decide
example : Pattern.Arg.band (.ptr (Pattern.Word.val 167)) (.literal (-16)) = none := by decide
example : Pattern.Arg.sltu (.literal 0) (.ptr ⟨.body,511⟩) = some (.literal 1) := by decide
example : Pattern.Arg.sltu (.literal 0) (.ptr ⟨.body,512⟩) = none := by decide

-- Unused registers and scratch cells are part of each transition.
private def stateCut : Cut := ⟨0,[.lit 0,.reg 1],[⟨40,8,.lit 1⟩]⟩
example : Pattern.ISA.same stateCut stateCut = true := by kernel_rfl
example : Pattern.ISA.same stateCut {stateCut with regs := [.lit 0,.reg 2]} = false := by kernel_rfl
example : Pattern.ISA.same stateCut {stateCut with cells := [⟨40,4,.lit 1⟩]} = false := by kernel_rfl
example : Pattern.ISA.same stateCut {stateCut with pc := 2} = false := by kernel_rfl

-- An old cell can be discarded if even one byte was definitely
-- overwritten. Merely having write permission is insufficient.
private def work (i : Nat) : Bool := decide (48 ≤ i ∧ i < 52)
private def oldCell : Cell := ⟨44,8,.reg 1⟩
private def newCell : Cell := ⟨48,4,.lit 1⟩
private def savedCell : Cell := ⟨52,8,.lit 3⟩
example : Family.Frame.covers work [] [newCell] [oldCell,savedCell] = true := by decide
example : Family.Frame.covers work [] [] [oldCell] = false := by decide
example : Family.Frame.covers work [newCell] [newCell] [oldCell] = false := by decide
example : Family.Frame.outside work savedCell = true := by decide
example : Family.Frame.outside work oldCell = false := by decide

-- Keep holes that cross either end of a local window. A hole that
-- only touches the boundary cannot intersect a contained load.
private def protectedFields : Family.Mask :=
  ⟨⟨1000,16⟩,[⟨88,4⟩,⟨92,12⟩,⟨120,12⟩,⟨128,8⟩,⟨124,4⟩]⟩
private def selected := Pattern.Sweep.focus protectedFields 100 28
example : selected.fields = [⟨92,12⟩,⟨120,12⟩,⟨124,4⟩] := by decide
example : ¬selected.outside 100 8 := by decide
example : selected.outside 104 16 := by decide
example : ¬selected.outside 116 8 := by decide

-- A single concrete execution cannot supply both status branches.
-- The data-free constructor recovers them from the file.
example {img : Image} {dt : File}
    (h : Feature.Evidence.derived.Valid img dt) :
    (Feature.Evidence.derived.loop? h).map (·.plan) = some (Feature.Canonical.layout dt) := rfl
example {img : Image} {dt : File} (xs : Feature.Pieces)
    (h : (Feature.Evidence.trace xs).Valid img dt) :
    (Feature.Evidence.trace xs).loop? h = none := rfl
example {img : Image} {dt : File} (p : Feature.Plan)
    (h : (Feature.Evidence.shared p).Valid img dt) :
    ((Feature.Evidence.shared p).loop? h).map (·.plan) = some p := rfl

-- Include both the ordinary four-block links within each group and
-- the explicit links between groups. An incomplete batch is allowed.
example : Family.Queries.batches .cpu [.one,.two,.three] = [3158] := by kernel_rfl
example : Family.Queries.batches .core (List.replicate 9 .one) = [676,4,81] := by kernel_rfl
example : Family.Queries.batches .core [] = [] := by kernel_rfl
-- With no device visits or chosen fields the two sweeps are the
-- only variable costs. Each sweep consumes 2,376 blocks.
example : (Family.Queries.path ⟨[.one,.one],[.one,.one],none⟩ .arguments).sum = 10286 := by kernel_rfl
example : (Family.Queries.path ⟨[.one,.one],[.one,.one],none⟩ .reservations).sum = 10540 := by kernel_rfl
example : (Family.Queries.path ⟨[.one,.one],[.one,.one],none⟩ .initramfs).sum = 5146 := by kernel_rfl

-- The first CPU and first core can have independent widths.
private def wide : Family.Queries.Names := ⟨[.three,.one],[.two,.one],none⟩
example : (Family.Queries.path wide .arguments).sum = 10310 := by kernel_rfl
example : (Family.Queries.path wide .reservations).sum = 10564 := by kernel_rfl
example : (Family.Queries.path wide .initramfs).sum = 5158 := by kernel_rfl
private def footprint (i j : Nat) : Family.Queries.Positions :=
  ⟨0,0,[],[],
    [⟨⟨⟨0,Runtime.Fdt.ascii "soc"⟩,[⟨Family.Queries.irq i,⟨0,0⟩⟩]⟩,0,false,0⟩,
     ⟨⟨⟨0,Runtime.Fdt.ascii "clint@2000000"⟩,[⟨Family.Queries.irq j,⟨0,0⟩⟩]⟩,1,true,2⟩]⟩
private def skew := {wide with positions := some (footprint 7 7)}
example : (Family.Queries.path skew .reservations).sum = 11326 := by kernel_rfl
example : (Family.Queries.path skew .arguments).sum = 10310 := by kernel_rfl
private def moved := {wide with positions := some (footprint 0 1)}
example : (Family.Queries.path moved .reservations).sum = 11396 := by kernel_rfl
example : Pattern.ISA.Lead.count .three = 3961 := by kernel_rfl
example : Family.Queries.schedule ⟨0,[]⟩ .arguments = [] := by kernel_rfl
example (img : Image) (dt : File) : Feature.Canonical.scan img dt [] = false := rfl
example (img : Image) : Family.Queries.arguments img ⟨0,[]⟩ = false := by kernel_rfl

namespace PropertyReader
open Family.Queries

-- Exercise the header reader independently of a platform fixture.
-- Both signed byte loads have bit 7 set. The slice includes exactly
-- one padding byte after a 131-byte payload.
private def file : File := ⟨160,[0xefcdab898300000003000000 <<< 128]⟩
private def readHeader (left : PAddr) (writeLimit : Nat := 272) : Option Cut :=
  let d : Data := ⟨Dtb.byte file,file.size,fun _ => 0,fun i => i < writeLimit,fun _ _ => none⟩
  let r := Regs.init |>.set 10 (.ptr 16) |>.set 11 (.lit (M0.Runtime.Stack.addr 256))
    |>.set 12 (.lit 0) |>.set 14 (.lit left)
  (Property.plan file d).apply (Cut.freeze Property.Header.pc ⟨r,[]⟩)

example : (readHeader 144).map (·.model.regs.get 9) = some (.lit 131) := by kernel_rfl
example : (readHeader 144).map (·.model.regs.get 11) = some (.lit 0x89abcdef) := by kernel_rfl
example : (readHeader 144).bind (lookup 256 8 ·.cells) = some (.ptr 160) := by kernel_rfl
example : (readHeader 144).bind (lookup 264 8 ·.cells) = some (.lit 0) := by kernel_rfl
example : readHeader 143 = none := by kernel_rfl
example : readHeader 145 = none := by kernel_rfl
example : readHeader 144 271 = none := by kernel_rfl

-- The byte at offset 28 is the first NUL after the five nonzero
-- bytes at 23..27. UTF-8 validity is checked later by the binary.
private def scan (left : Nat) (key : List Nat) :=
  let d : Data := ⟨Dtb.byte file,file.size,fun _ => 0,fun _ => false,fun _ _ => none⟩
  let s := Property.Name.frame ⟨Regs.init.set 11 (.ptr 23),[]⟩ 23 0 left (.reg 14)
  (Property.Name.scan file d 23 left key).apply (Cut.freeze M0.Runtime.Node.Name.loop s)

private def octets := [0x83,0x89,0xab,0xcd,0xef]
example : (scan 6 octets).map (·.model.regs.get 13) = some (.ptr 28) := by kernel_rfl
example : scan 5 octets = none := by kernel_rfl
example : scan 6 (octets.take 4) = none := by kernel_rfl
end PropertyReader

-- Even a one-byte overlap with an edited status disqualifies a property
-- header. A field ending immediately before it is disjoint.
private def edited : Family.Mask := ⟨⟨50,16⟩,[⟨80,4⟩,⟨100,5⟩]⟩
example : Feature.Choices.headers edited ⟨0,[]⟩ 89 1 = false := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 88 1 = true := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 104 1 = false := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 105 1 = true := by kernel_rfl

-- RAM and reg cells receive the same protection as status strings.
example : Feature.Choices.headers edited ⟨0,[]⟩ 65 1 = false := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 66 1 = true := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 69 1 = false := by kernel_rfl
example : Feature.Choices.headers edited ⟨0,[]⟩ 84 1 = true := by kernel_rfl

-- Skip a complete nested subtree and reject its truncated version.
private def nested := File.pack ⟨#[0,0,0,1,97,0,0,0,0,0,0,1,98,0,0,0,0,0,0,2,0,0,0,2]⟩
example : Family.Queries.skip nested 24 0 0 6 = some 24 := by kernel_rfl
example : Family.Queries.skip nested 20 0 0 6 = none := by kernel_rfl
example : Family.Raw.encoded (File.pack ⟨#[111,107,97,121,0]⟩) 0 = true := by kernel_rfl
example : Family.Raw.encoded (File.pack "fail!".toUTF8) 0 = false := by kernel_rfl

-- Detect any additional trust requirement introduced by the fast checks.
run_cmd do
  let original ← Lean.collectAxioms ``Family.Agreement.child_ok
  for name in [``Pattern.checked, ``Pattern.run_ok, ``Pattern.child_ok,
      ``Family.Frame.extend, ``Pattern.Sweep.observes_eq,
      ``Pattern.Sweep.series_ok, ``Pattern.Sweep.advance_eq,
      ``Pattern.Discovery.guarded_eq, ``Pattern.Search.guarded_eq, ``Pattern.shared_ok, ``Pattern.Topology.check_ok,
      ``Pattern.covered_ok, ``Pattern.guarded_eq,
      ``Pattern.valid_eq, ``Pattern.ISA.advance_eq, ``Pattern.ISA.Lead.advance_eq,
      ``Feature.Canonical.sound, ``Feature.Canonical.fromFile, ``Feature.Canonical.blocks_eq,
      ``Family.CpuLayout.cpuCheck_of_branches, ``Family.Selections.classified,
      ``Family.Queries.trace, ``Family.Queries.reduce, ``Family.Queries.replay_eq,
      ``Family.Queries.scheduled_eq, ``Family.FromFile.Ready.template,
      ``Feature.Plan.evidence, ``Feature.Evidence.sound, ``Feature.Evidence.loop?,
      ``Family.LoopProof.layout?, ``Family.Raw.decoded, ``Family.Raw.hit_of_encoded,
      ``Family.FromFile.harts_eq, ``Family.FromFile.topology_eq,
      ``Family.Uniform.instantiate, ``Family.Uniform.configured] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !original.contains n
    unless extra.isEmpty do throwError "{name} adds dependencies {extra}"

-- The complete load must be disjoint, including a partial overlap at either end.
private def allowed (offset : Nat) (op : Load) : Bool :=
  Family.permits ⟨⟨44,16⟩,[⟨84,4⟩,⟨100,5⟩]⟩ ⟨Regs.init.set 5 (.ptr (BitVec.ofNat 64 offset)),[]⟩ (.load op 1 5 0)

example : allowed 43 .lbu = true := by kernel_rfl
example : allowed 44 .lbu = false := by kernel_rfl
example : allowed 59 .lbu = false := by kernel_rfl
example : allowed 60 .lbu = true := by kernel_rfl
example : allowed 40 .ld = false := by kernel_rfl
example : allowed 56 .ld = false := by kernel_rfl
example : allowed 64 .ld = true := by kernel_rfl
example : allowed 80 .ld = false := by kernel_rfl
example : allowed 88 .ld = true := by kernel_rfl
example : allowed 96 .ld = false := by kernel_rfl
example : allowed 104 .lbu = false := by kernel_rfl
example : allowed 105 .lbu = true := by kernel_rfl

private def cells : Cells := [⟨0,8,.lit 0x1122334455667788⟩,⟨8,8,.ptr 24⟩]
private def changed := Cell.put ⟨3,1,.lit 0xaa⟩ cells

example : peek 3 1 cells = some (.lit 0x55) := by decide
example : peek 3 1 changed = some (.lit 0xaa) := by decide
example : peek 0 8 changed = none := by decide
example : peek 8 8 changed = some (.ptr 24) := by decide
example : peek 8 1 changed = none := by decide

private def plain : Span := ⟨0x80000000,8,fun _ => 0⟩
private def flip (j : Nat) : Span := { plain with bytes := fun k => if k = j then 1 else 0 }

example : Snapshot.same plain (flip 8) = true := by decide
example : Snapshot.same plain (flip 7) = false := by decide
example : Snapshot.same plain {plain with len := 7} = false := by decide
example : Snapshot.same plain {plain with base := plain.base + 1} = false := by decide

example : cpuName ⟨5,[0x3040757063]⟩ 0 5 = true := by decide +kernel
example : cpuName ⟨4,[0x3040757063]⟩ 0 5 = false := by decide +kernel
example : cpuName ⟨7,[0x70616d2d757063]⟩ 0 7 = false := by decide +kernel

example : Child.Kind.delta (.cpu true) = 1 := rfl
example : Child.Kind.delta (.cpu false) = 0 := rfl
example : Child.Kind.delta .topology = 0 := rfl
example (img : Image) (dt : File) :
    Child.check img dt (Child.counting true) ⟨0,0,0,0,0⟩ = false := by kernel_rfl

-- The first linked block saves the caller and reaches slice::split.
-- Removing access to just the last byte of the link slot must stop it.
private def entry := M0.Runtime.Reloc.Args.start ⟨0,[]⟩
private def stackOnly (limit : Nat) : Data :=
  ⟨fun _ => 0,0,fun _ => 0,fun j => j < limit,fun _ _ => none⟩

example : (Cut.advance (stackOnly 0xe10) entry 1).map Cut.pc = some KA.splitNext := by
  kernel_rfl

example : Cut.advance (stackOnly 0xe0f) entry 1 = none := by kernel_rfl

example : (Cut.advance (stackOnly 0xe10) entry 1).bind
    (fun c => lookup 0xe08 8 c.cells) = some (.lit (rv_pc% KA.chosen [22])) := by kernel_rfl

example : (Cut.advance (stackOnly 0xe10) entry 1).bind
    (fun c => lookup 0xe08 8 c.cells) ≠ some (.lit (rv_pc% KA.chosen [24])) := by decide +kernel

-- SRLIW first truncates to 32 bits and sign extends its 32-bit result.
example : (Regs.init.set 5 (.lit 0xffffffffffffffff)).integer (.srliw 5 24) =
    some (.lit 255) := by decide +kernel
example : (Regs.init.set 5 (.lit 0x80000000)).integer (.srliw 5 0) =
    some (.lit 0xffffffff80000000) := by decide +kernel
example : Regs.init.integer (.srliw 5 24) = none := by decide +kernel

-- The search must leave the saved DTB, first RAM record and count intact.
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x6d10 = false := by kernel_rfl
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x9d1f = false := by kernel_rfl
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x9d20 = true := by kernel_rfl

-- Both searches return None, but at different addresses in the caller.
private def returned (j : Nat) : Cut := Cut.freeze Runtime.Geometry.CollectEnd.pc
  (Reserve.seed Runtime.Geometry.CollectEnd.initial [⟨j,8,.lit 0⟩])
example : Reserve.noInitrd (returned 0x9e08) = true := by kernel_rfl
example : Reserve.noInitrd (returned 0x9de8) = false := by kernel_rfl
example : Reserve.noInitrd (returned 0x9d58) = false := by kernel_rfl
example : Reserve.flag (fun _ => 0xff) = 0xffffffffffffff00 := by decide +kernel

-- Only offsets strictly inside the bound of Env.below are non-null.
example : Value.sltu (.lit 0) (.ptr 0) = some (.lit 1) := by decide
example : Value.sltu (.lit 0) (.ptr 0xffffffff) = some (.lit 1) := by decide
example : Value.sltu (.lit 0) (.ptr 0x100000000) = none := by decide
example : Value.sltu (.lit 1) (.ptr 0) = none := by decide
example : Value.sltu (.lit 5) (.lit 4) = some (.lit 0) := by decide

-- The last stack byte before saved s11 is writable. The slot is protected.
example (img : Image) (dt : File) : (Feature.data img dt).writable 0x3ee7 = true := by kernel_rfl
example (img : Image) (dt : File) : (Feature.data img dt).writable 0x3ee8 = false := by kernel_rfl

private def masks (high : PAddr) := Cut.freeze Feature.stop
  ⟨Regs.init.set 2 (.lit KernelInit.frameSP),[⟨0x3cf0,8,.lit KernelInit.Isa.low⟩,⟨0x3cf8,8,.lit high⟩]⟩

example : Feature.Final (masks KernelInit.Isa.high) := by decide +kernel
example : ¬Feature.Final (masks (KernelInit.Isa.high+1)) := by decide +kernel
example : ¬Feature.Final {masks KernelInit.Isa.high with pc := KA.cpus} := by decide +kernel
example : Child.Route.flags ⟨0,[]⟩ = none := by decide +kernel
example : hartCountOK ⟨0,[]⟩ 1 = false := by decide +kernel

namespace Placement
open M0.Runtime M0.Runtime.Geometry M0.Runtime.DtbPlacement

-- Isolate placement arithmetic from ELF loading and DTB parsing.
-- The blob occupies two pages, with a partially used second page.
private def geometry (size pa : Nat) (harts : Nat := 8) : BootConfig :=
  ⟨⟨0x80000000,size⟩,harts,0x200000,0x80000000+size-pa,0x10f6⟩

private def addresses (size : Nat) (harts : Nat := 8) : DtbPlacement.Range :=
  boundsFor ⟨⟨0,[]⟩,0x80200000,[]⟩ 0x10f6 ⟨0x80000000,size⟩ harts 0x200000

-- On a 128 GiB board the array needs 2 GiB. A low DTB leaves room
-- after it, while a DTB near the end of RAM leaves room before it.
example : Suitable (geometry (2^37) 0xe0000000) ∧ ¬lowRoom (geometry (2^37) 0xe0000000) ∧
    Suitable (geometry (2^37) (2^37)) ∧ ¬lowRoom (geometry (2^37) (2^37)) := by decide +kernel
example : (addresses (2^37)).contains 0xe0000000 ∧ (addresses (2^37)).contains (2^37) := by
  decide +kernel

-- A 1 TiB bank extends past the bootstrap mapping. Check the last
-- address where the full DTB is mapped and the first page beyond it.
example : Suitable (geometry (2^40) (2^39-8192)) ∧ ¬Suitable (geometry (2^40) (2^39-4096)) := by
  decide +kernel
example : (addresses (2^40)).contains (2^39-8192) ∧
    ¬(addresses (2^40)).contains (2^39-4096) ∧
    ¬(addresses (2^40)).contains (2^39-8193) := by decide +kernel

-- A large AP arena leaves too little low memory for descriptors.
-- Give the DTB 128 MiB of rounded space for the large hart list.
-- Inside the gap neither high span can fit the contiguous request.
private def splitCase (pa : Nat) : BootConfig :=
  {geometry 0x8b000000 pa 520000 with dtbBytes := 0x7ffffff}
private def splitRange := boundsFor ⟨⟨0,[]⟩,0x80200000,[]⟩ 0x7ffffff
  ⟨0x80000000,0x8b000000⟩ 520000 0x200000

example : splitRange.gap = some (0x100d40000,0x1022c0000) ∧
    splitRange.contains 0x100d40000 ∧ ¬splitRange.contains 0x100d41000 ∧
    ¬splitRange.contains 0x1022bf000 ∧ splitRange.contains 0x1022c0000 := by decide +kernel
example : Suitable (splitCase 0x100d40000) ∧ ¬Suitable (splitCase 0x100d41000) ∧
    ¬Suitable (splitCase 0x1022bf000) ∧ Suitable (splitCase 0x1022c0000) := by decide +kernel
example : maxBankSize (splitCase 0x100d40000) = 0x8b000000 ∧
    maxBankSize (splitCase 0x100d41000) = 0x8afc0000 := by decide +kernel

-- Track the same physical limit with an unaligned first 256 KiB group.
private def shifted := {splitCase 0x100d40000 with ram := ⟨0x80001000,0x8afff000⟩}
example : shifted.Valid ∧ Suitable shifted ∧ maxBankSize shifted = shifted.ram.size :=
  ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel⟩

-- An exactly full low pool can start a high allocation. One extra
-- CPU-local page would already exceed the AP arena bound.
private def full (n : Nat) := {splitCase 0x1022c0000 with harts := n}
example : metaStart (full 522612) = 2^32 ∧
    Suitable (full 522612) ∧ ¬Suitable (full 522613) := by
  decide +kernel

end Placement

end Tests.Reloc
