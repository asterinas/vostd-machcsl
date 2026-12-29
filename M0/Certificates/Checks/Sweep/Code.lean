import M0.Layout.FdtKeys
import M0.Runtime.Reloc.Split
import M0.Certificates.Checks.ISA.Segment
import M0.Certificates.Checks.Topology.Boundary

/-! CPU subtrees skipped by the generic FDT search. Each invocation
has its own stack pointer, iterator slot and search key length. -/
namespace M0.Runtime.Reloc.Pattern.Sweep
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open ISA (Snapshot)

structure Frame where
  sp : Nat
  cursor : Nat
  key : Nat

def args : Frame := ⟨0xcb20,0xce50,6⟩
def argsAgain : Frame := ⟨0xc9f0,0xcce0,6⟩
def initrd : Frame := ⟨0x6880,0x6b70,6⟩
def reserved : Frame := ⟨0x6950,0x6c40,15⟩
def reservedAgain : Frame := ⟨0x6950,0x6cb8,7⟩

inductive Kind where
  | cpu | core
  deriving DecidableEq

/-- Inside cpu-map/cluster0 there are two further 80-byte frames. -/
def Frame.stack (f : Frame) (k : Kind) := if k = .cpu then f.sp else f.sp-160

def Kind.depth : Kind → Nat
  | .cpu => 352
  | .core => 272

def Kind.reads (k : Kind) (form : Form) : Footprint :=
  match k with
  | .cpu => Probe.cpu form
  | .core => Topology.reads false form

/-- Use an aligned base for each subtree, including core names
which begin in a node at offset 4 modulo 8. -/
def Kind.offset (k : Kind) : PAddr := if k = .cpu then 0 else 12
def Kind.stop (k : Kind) : Word :=
  if k = .cpu then ⟨.tail,24⟩ else ⟨.body,44⟩

def Kind.room (k : Kind) : Nat :=
  if k = .cpu then cpuRoom else Topology.coreRoom

def Kind.rest (k : Kind) : Word :=
  if k = .cpu then ⟨.tailRoom,followingRoom⟩ else ⟨.remaining,Topology.coreRoom - 32⟩

def Frame.writes (f : Frame) (k : Kind) (i : Nat) : Bool :=
  let sp := f.stack k
  decide ((sp-k.depth ≤ i ∧ i < sp-80) ∨ (sp-72 ≤ i ∧ i < sp) ∨
    (f.cursor ≤ i ∧ i < f.cursor+16))

section
variable [Stack.Window]

def Frame.path (f : Frame) (k : Kind) : Path :=
  match k with
  | .cpu => .split (Payload.cpu ⟨.body,348⟩ ⟨.remaining,cpuRoom - 348⟩ (Stack.addr f.cursor)) 139
  | .core => .plain

def Frame.reads (f : Frame) (k : Kind) (form : Form) :=
  (f.path k).reads (k.reads form)

def startPC : PAddr := (rv_pc% KA.skipNode [35])

/-- Register a7 still holds the previous search value. Allow it to vary
independently of the CPU index. The loop overwrites it before use. -/
def input (f : Frame) (k : Kind) : Snapshot :=
  let sp := f.stack k
  ⟨startPC,
   [.reg 0, .literal (rv_pc% KA.skipNode [127]),
    .literal (Stack.addr (sp-80)), .reg 3, .reg 4, .literal 4, .literal 240, .literal 48,
    .literal (Stack.addr f.cursor), .literal KA.deviceTree, .lit ⟨.remaining,k.room⟩,
    .literal 1, .literal 0x1000000, .literal 0x1000000, .literal 0, .literal 0,
    .literal 65280, .lit ⟨.outer,FdtKeys.utf8⟩, .ptr ⟨.body,k.offset⟩,
    .literal 3, .ptr ⟨.structOffset,64⟩, .ptr ⟨.afterField .platform,476⟩,
    .literal (Stack.addr (f.sp+168)), .lit ⟨.roomAfter .platform,-472⟩, .literal (Ascii.idx f.key),
    .literal 0, .literal 0, .lit ⟨.roomAfter .platform,-476⟩, .literal (-65), .literal (-64),
    .literal 244, .literal (-113)],
   [⟨sp-72,4,.literal 1⟩, ⟨sp-40,8,.literal 3⟩, ⟨sp-32,8,.literal 0x1000000⟩,
    ⟨sp-24,8,.literal KA.deviceTree⟩, ⟨sp-16,8,.literal (Stack.addr f.cursor)⟩,
    ⟨sp-8,8,.literal (rv_pc% KA.skipNode [127])⟩]⟩

private def cpuCells (f : Frame) : Facts :=
  let sp := f.sp
  [⟨sp-72,4,.literal 2⟩, ⟨f.cursor+8,8,.lit ⟨.tailRoom,followingRoom⟩⟩,
    ⟨f.cursor,8,.ptr ⟨.tail,24⟩⟩, ⟨sp-152,4,.literal 2⟩,
    ⟨sp-128,8,.literal 4⟩, ⟨sp-136,8,.ptr ⟨.tail,12⟩⟩,
    ⟨sp-144,8,.literal 7⟩, ⟨sp-256,8,.literal 0⟩,
    ⟨sp-240,8,.literal 7⟩, ⟨sp-248,8,.ptr ⟨.names,221⟩⟩,
    ⟨sp-352,8,.lit ⟨.roomAfter .platform,-476⟩⟩, ⟨sp-344,8,.literal 0⟩,
    ⟨sp-336,8,.literal 0⟩, ⟨sp-328,8,.literal (Ascii.idx f.key)⟩,
    ⟨sp-320,8,.lit ⟨.roomAfter .platform,-472⟩⟩, ⟨sp-312,8,.literal (Stack.addr (f.sp+168))⟩,
    ⟨sp-304,8,.ptr ⟨.afterField .platform,476⟩⟩, ⟨sp-296,8,.ptr ⟨.structOffset,64⟩⟩,
    ⟨sp-288,8,.literal 3⟩, ⟨sp-280,8,.ptr ⟨.tail,12⟩⟩,
    ⟨sp-272,8,.literal 4⟩, ⟨sp-264,8,.literal (Stack.addr (sp-152))⟩,
    ⟨sp-232,8,.literal (rv_pc% KA.nodeProperty [86])⟩, ⟨sp-192,8,.literal 0x3000000⟩,
    ⟨sp-184,8,.literal KA.deviceTree⟩, ⟨sp-176,8,.literal (Stack.addr f.cursor)⟩,
    ⟨sp-168,8,.literal (rv_pc% KA.skipNode [95])⟩, ⟨sp-224,8,.lit ⟨.roomAfter .platform,-472⟩⟩,
    ⟨sp-216,8,.literal (Stack.addr (f.sp+168))⟩, ⟨sp-208,8,.ptr ⟨.afterField .platform,476⟩⟩,
    ⟨sp-200,8,.ptr ⟨.structOffset,64⟩⟩, ⟨sp-120,8,.literal 3⟩,
    ⟨sp-112,8,.literal 0x1000000⟩, ⟨sp-104,8,.literal KA.deviceTree⟩,
    ⟨sp-96,8,.literal (Stack.addr f.cursor)⟩, ⟨sp-88,8,.literal (rv_pc% KA.skipNode [127])⟩,
    ⟨sp-48,8,.literal 11⟩, ⟨sp-56,8,.ptr ⟨.body,280⟩⟩,
    ⟨sp-64,8,.literal 8⟩, ⟨sp-160,8,.literal 8⟩,
    ⟨sp-40,8,.literal 3⟩, ⟨sp-32,8,.literal 0x1000000⟩,
    ⟨sp-24,8,.literal KA.deviceTree⟩, ⟨sp-16,8,.literal (Stack.addr f.cursor)⟩,
    ⟨sp-8,8,.literal (rv_pc% KA.skipNode [127])⟩]

private def coreCells (f : Frame) : Facts :=
  let sp := f.stack .core
  [⟨sp-72,4,.literal 2⟩, ⟨f.cursor+8,8,.lit ⟨.remaining,Topology.coreRoom - 32⟩⟩,
    ⟨f.cursor,8,.ptr ⟨.body,44⟩⟩, ⟨sp-48,8,.literal 4⟩,
    ⟨sp-56,8,.ptr ⟨.body,36⟩⟩, ⟨sp-64,8,.literal 3⟩,
    ⟨sp-176,8,.literal 0⟩, ⟨sp-160,8,.literal 3⟩,
    ⟨sp-168,8,.ptr ⟨.names,267⟩⟩, ⟨sp-272,8,.lit ⟨.roomAfter .platform,-476⟩⟩,
    ⟨sp-264,8,.literal 0⟩, ⟨sp-256,8,.literal 0⟩,
    ⟨sp-248,8,.literal (Ascii.idx f.key)⟩, ⟨sp-240,8,.lit ⟨.roomAfter .platform,-472⟩⟩,
    ⟨sp-232,8,.literal (Stack.addr (f.sp+168))⟩, ⟨sp-224,8,.ptr ⟨.afterField .platform,476⟩⟩,
    ⟨sp-216,8,.ptr ⟨.structOffset,64⟩⟩, ⟨sp-208,8,.literal 3⟩,
    ⟨sp-200,8,.ptr ⟨.body,36⟩⟩, ⟨sp-192,8,.literal 4⟩,
    ⟨sp-184,8,.literal (Stack.addr (sp-72))⟩, ⟨sp-152,8,.literal (rv_pc% KA.nodeProperty [86])⟩,
    ⟨sp-112,8,.literal 0x3000000⟩, ⟨sp-104,8,.literal KA.deviceTree⟩,
    ⟨sp-96,8,.literal (Stack.addr f.cursor)⟩, ⟨sp-88,8,.literal (rv_pc% KA.skipNode [95])⟩,
    ⟨sp-144,8,.lit ⟨.roomAfter .platform,-472⟩⟩, ⟨sp-136,8,.literal (Stack.addr (f.sp+168))⟩,
    ⟨sp-128,8,.ptr ⟨.afterField .platform,476⟩⟩, ⟨sp-120,8,.ptr ⟨.structOffset,64⟩⟩,
    ⟨sp-40,8,.literal 3⟩, ⟨sp-32,8,.literal 0x1000000⟩,
    ⟨sp-24,8,.literal KA.deviceTree⟩, ⟨sp-16,8,.literal (Stack.addr f.cursor)⟩,
    ⟨sp-8,8,.literal (rv_pc% KA.skipNode [127])⟩]

def output (f : Frame) (k : Kind) : Snapshot :=
  let regs := (input f k).regs
  ⟨(rv_pc% KA.skipNode [129]),
   regs |>.set 2 (.literal (Stack.addr (f.stack k))) |>.set 10 (.lit k.rest)
     |>.set 11 (.ptr k.stop) |>.set 12 (.literal 2) |>.set 13 (.literal 0x2000000)
     |>.set 14 (.literal 0x2000000) |>.set 16 (.literal 0) |>.set 17 (.literal 65280)
     |>.set 18 (.literal 0x1000000),
   if k = .cpu then cpuCells f else coreCells f⟩

def blocks (k : Kind) (form : Form) : Nat :=
  match k with
  | .cpu => match form with
    | .one => 1046
    | .two => 1050
    | .three => 1054
  | .core => Topology.blocks form - 4

def checked (f : Frame) (k : Kind) (form : Form) : Bool :=
  match (f.path k).run (f.reads k form) (f.writes k) startPC (input f k).state (blocks k form) with
  | none => false
  | some (pc,t) => pc == (output f k).pc && decide (Same t (output f k).state)

end

set_option maxHeartbeats 48000000

theorem args_checked (k : Kind) (form : Form) : @checked Stack.Window.whole args k form = true := by
  cases k <;> cases form <;> kernel_rfl

theorem argsAgain_checked (k : Kind) (form : Form) : @checked Stack.Window.whole argsAgain k form = true := by
  cases k <;> cases form <;> kernel_rfl

theorem initrd_checked (k : Kind) (form : Form) : @checked Stack.Window.deep initrd k form = true := by
  cases k <;> cases form <;> kernel_rfl

theorem reserved_checked (k : Kind) (form : Form) : @checked Stack.Window.deep reserved k form = true := by
  cases k <;> cases form <;> kernel_rfl

theorem reservedAgain_checked (k : Kind) (form : Form) : @checked Stack.Window.deep reservedAgain k form = true := by
  cases k <;> cases form <;> kernel_rfl

end M0.Runtime.Reloc.Pattern.Sweep
