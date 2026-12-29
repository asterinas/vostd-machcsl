import M0.Certificates.LinkedKeys
import M0.Certificates.Checks.ISA.Segment

/-! Join the disabled path and the enabled return path at the next
CPU status. The same iterator footprint is translated by one subtree.
The enabled path retains additional scratch slots until the join. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def shiftArg : Arg → Arg
  | .ptr w => if w.axis = .body then .ptr (w.shift 400) else .ptr w
  | .lit w => if w.axis = .remaining then .lit (w.shift (-400)) else .lit w
  | .reg r => .reg r

private def atNext (p : Probe) : Probe := {p with addr := shiftArg p.addr}

private def relocatedIndex : Arg → Nat
  | .ptr ⟨.prior,_⟩ => 0
  | .ptr w =>
    if w.axis = .body then
      if w.low.toNat < 400 then 0 else Probe.index (.ptr (w.shift (-400)))
    else Probe.index (.ptr w)
  | _ => 0

private def keys : List Probe :=
  [ro LinkedKeys.status .lbu 115,ro (LinkedKeys.status + 0x1) .lbu 116,
   ro (LinkedKeys.status + 0x2) .lbu 97,ro (LinkedKeys.status + 0x3) .lbu 116,
   ro (LinkedKeys.status + 0x4) .lbu 117,ro (LinkedKeys.status + 0x5) .lbu 115,
   ro LinkedKeys.cpu .lbu 99,ro (LinkedKeys.cpu + 0x1) .lbu 112,
   ro (LinkedKeys.cpu + 0x2) .lbu 117]

private def disabled : List Probe :=
  let read (i : PAddr) (op : Load) (x : PAddr) : Probe := ⟨.ptr ⟨.prior,i⟩,op,.literal x⟩
  [read 72 .lbu 102,read 72 .lb 102,read 73 .lb 97,read 73 .lbu 97,
   read 74 .lb 105,read 74 .lbu 105,read 75 .lb 108,read 76 .lb 0]

/-- Place the new record at displacement 400 from an aligned base.
The previous CPU has independent coordinates. -/
def path : Path :=
  .split (Payload.cpu ⟨.body,748⟩ ⟨.remaining,cpuRoom - 348⟩ (Stack.addr 0x3d38)) 449

def iteratorReads (skip : Bool) (form : Form) : Footprint :=
  let t := (Probe.table form).map fun b => b.map atNext
  let xs := (if skip then disabled else []) ++ keys ++ t.headD []
  path.reads ⟨relocatedIndex,xs :: t.tail⟩

/-- The counter increment and mask update precede the enabled path.
They have their own proof for both old mask states. -/
def resume : Snapshot :=
  let regs := (((((output.regs.set 1 (.literal (rv_pc% KA.extensionInit [66]))).set 10
    (.literal (KA.sp - 0x2c8))).set 11 (.lit ⟨.tailRoom,followingRoom⟩)).set 12 (.literal 4)).set
    19 (.literal 0x27e5c80011ad)).set 25 (.literal 0x20250090)
  let cells := [⟨0x3d80,1,.literal 0⟩,⟨0x3d40,8,.lit ⟨.tailRoom,followingRoom⟩⟩,
    ⟨0x3e68,8,.literal 116⟩,⟨0x3e48,8,.literal 111⟩] ++
    output.cells.take 10 ++ output.cells.drop 12
  ⟨(rv_pc% KA.peekU32 [3]),regs,cells⟩

def nextEntry (form : Form) : Snapshot :=
  let rename : Arg → Arg := fun v => match v with
    | .lit w => if w.axis = .outer then .literal (Ascii.idx form.length) else shiftArg v
    | _ => shiftArg v
  ⟨entry.pc,entry.regs.map rename,entry.cells.map fun c => {c with value := rename c.value}⟩

/-- At a back edge the remaining-length parameter is relative to the
next slot. This keeps the lower bound through its last property. -/
def rebase (a : Snapshot) : Snapshot :=
  let f : Arg → Arg := fun v => match v with
    | .lit w => if w.axis = .remaining then .lit (w.shift 400) else v
    | _ => v
  { a with regs := a.regs.map f, cells := a.cells.map fun c => {c with value := f c.value} }

/-- Old frame facts survive the back edge, even when their record is
wider or shorter than its successor. The saved end cursor already
points at the new record. -/
def previousArg (bias : PAddr) : Arg → Arg
  | .ptr ⟨.body,k⟩ => .ptr ⟨.prior,k⟩
  | .lit ⟨.remaining,k⟩ => .lit ⟨.priorRoom,k⟩
  | .ptr ⟨.tail,k⟩ => .ptr ⟨.body,376+k⟩
  | .lit ⟨.tailRoom,k⟩ => .lit ⟨.remaining,bias+k⟩
  | x => x

def previous (bias : PAddr) (s : Snapshot) : Snapshot :=
  {s with
    regs := s.regs.map (previousArg bias)
    cells := s.cells.map fun c => {c with value := previousArg bias c.value}}

def extra : Facts :=
  let cs := (previous 400 resume).cells
  cs.take 1 ++ (cs.drop 4).take 2 ++ (cs.drop 7).take 7 ++
    (cs.drop 36).take 4 ++ (cs.drop 68).take 20

def retained (form : Form) : Snapshot :=
  let c := rebase (nextEntry form)
  {c with cells := c.cells.take 76 ++ extra ++ c.cells.drop 76}

def skip (f : Form) : Segment :=
  ⟨previous 400 entry,rebase (nextEntry f),iteratorReads true f,340 + f.blocks,path⟩

def back (f : Form) : Segment :=
  ⟨previous 400 resume,retained f,iteratorReads false f,304 + f.blocks,path⟩

end M0.Runtime.Reloc.Pattern.ISA
