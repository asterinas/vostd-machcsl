import M0.Code.Advance
import M0.Certificates.Family.Queries.Property

/-! The linked parser scans a slice for NUL, '@' or a non-ASCII byte. The caller may
enter after a prefix of the slice. On a miss the last byte is still
live in a temporary register at the loop's fall-through instruction. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteScan
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

/-- A node name is a relocatable DTB slice. The query passed by
the caller can instead point into immutable ELF data. -/
inductive Storage where
  | tree
  | image

def Storage.address : Storage → PAddr → Value
  | .tree => .ptr
  | .image => .lit

def Storage.text (src : Storage) (d : Data) : Bytes :=
  match src with
  | .tree => d.text
  | .image => fun j => d.ro (roOffset (BitVec.ofNat 64 j))

def Storage.limit (src : Storage) (d : Data) : Nat :=
  match src with
  | .tree => d.size
  | .image => 2^64

def Storage.valid [Stack.Window] (src : Storage) (h : Mask) (j : Nat) : Bool :=
  match src with
  | .tree => decide (h.outside j 1)
  | .image =>
    let a := BitVec.ofNat 64 j
    legal a 1 Stack.localBank && !inStack a 1 && inRO a 1

inductive Loop where
  | property
  | skip
  | child (padding : PAddr)
  | stem
  | indexed
  | tail
  | split (delimiter : PAddr)
  | head (delimiter : PAddr)
  | finishAligned (delimiter : PAddr)

def Loop.start : Loop → PAddr
  | .property => Node.Name.loop
  | .skip => rv_pc% KA.skipNode [42]
  | .child _ => rv_pc% KA.nodeFind [77]
  | .stem => rv_pc% KA.nodeFind [137]
  | .indexed => rv_pc% KA.cstrNew [3]
  | .tail => rv_pc% KA.fromUtf8 [63]
  | .split _ => rv_pc% KA.splitNext [40]
  | .head _ => rv_pc% KA.memchrAligned [13]
  | .finishAligned _ => rv_pc% KA.memchrAligned [47]

def Loop.next : Loop → PAddr
  | .property => Node.Name.step
  | .skip => rv_pc% KA.skipNode [44]
  | .child _ => rv_pc% KA.nodeFind [79]
  | .stem => rv_pc% KA.nodeFind [139]
  | .indexed => rv_pc% KA.cstrNew [6]
  | .tail => rv_pc% KA.fromUtf8 [65]
  | .split _ => rv_pc% KA.splitNext [42]
  | .head _ => rv_pc% KA.memchrAligned [15]
  | .finishAligned _ => rv_pc% KA.memchrAligned [49]

def Loop.hit : Loop → PAddr
  | .property => Node.Name.found
  | .skip => rv_pc% KA.skipNode [54]
  | .child _ => rv_pc% KA.nodeFind [97]
  | .stem => rv_pc% KA.nodeFind [154]
  | .indexed => rv_pc% KA.cstrNew [9]
  | .tail => rv_pc% KA.fromUtf8 [103]
  | .split _ => rv_pc% KA.splitNext [52]
  | .head _ => rv_pc% KA.memchrAligned [57]
  | .finishAligned _ => rv_pc% KA.memchrAligned [54]

def Loop.miss : Loop → PAddr
  | .property => rv_pc% KA.strAtOffset [22]
  | .skip => rv_pc% KA.skipNode [47]
  | .child _ => rv_pc% KA.nodeFind [84]
  | .stem => rv_pc% KA.nodeFind [142]
  | .indexed => rv_pc% KA.cstrNew [8]
  | .tail => rv_pc% KA.fromUtf8 [68]
  | .split _ => rv_pc% KA.splitNext [45]
  | .head _ => rv_pc% KA.memchrAligned [18]
  | .finishAligned _ => rv_pc% KA.memchrAligned [52]

/-- The UTF-8 tail checks the sign of the loaded byte. The other
sites compare an unsigned byte against a single delimiter. -/
inductive Decode where
  | signed
  | unsigned

def Decode.op : Decode → Load
  | .signed => .lb
  | .unsigned => .lbu

def Decode.word (kind : Decode) (x : BitVec 8) : PAddr :=
  match kind with
  | .signed => x.signExtend 64
  | .unsigned => x.setWidth 64

def Loop.decode : Loop → Decode
  | .tail => .signed
  | _ => .unsigned

def Loop.test (l : Loop) (x : BitVec 8) : Bool :=
  match l with
  | .tail => (l.decode.word x).slt 0
  | .stem => l.decode.word x == 64
  | .split delimiter | .head delimiter | .finishAligned delimiter => delimiter == l.decode.word x
  | _ => l.decode.word x == 0

def Loop.dst : Loop → Reg
  | .property => 14
  | .skip | .indexed | .split _ | .finishAligned _ => 13
  | .head _ => 17
  | .child _ | .stem => 15
  | .tail => 25

def Loop.cursor : Loop → Reg
  | .property | .tail => 13
  | .skip => 12
  | .indexed => 10
  | .split _ => 11
  | .child _ | .stem | .finishAligned _ => 14
  | .head _ => 16

def Loop.counter : Loop → Reg
  | .property | .child _ => 12
  | .skip | .indexed | .finishAligned _ => 11
  | .head _ => 14
  | .stem | .split _ => 10
  | .tail => 18

/-- The child search counts NOP tokens before the opening tag.
Its remaining-length test compares against this padding in s9. -/
def Loop.setup (l : Loop) (r : Regs) (total : Nat) : Regs :=
  match l with
  | .property | .skip => r.set 10 (.lit (Node.Name.count total))
  | .child pad => (r.set 23 (.lit (pad + BitVec.ofNat 64 total + 4))).set 25 (.lit pad)
  | .tail => r.set 16 (.lit (Node.Name.count total))
  | .indexed => r.set 12 (.lit (BitVec.ofNat 64 total))
  | .stem => (r.set 12 (.lit (Node.Name.count total))).set 13 (.lit 64)
  | .split delimiter => (r.set 12 (.lit (Node.Name.count total))).set 19 (.lit delimiter)
  | .head delimiter => (r.set 15 (.lit (Node.Name.count total))).set 10 (.lit delimiter)
  | .finishAligned delimiter => (r.set 12 (.lit (Node.Name.count total))).set 10 (.lit delimiter)

/-- The CStr helper keeps its base register fixed and increments
a positive index. The inlined searches advance the pointer directly. -/
def Loop.index (l : Loop) (used : Nat) : PAddr :=
  match l with
  | .indexed => BitVec.ofNat 64 used
  | _ => Node.Name.count used

def Loop.base (l : Loop) (j used : Nat) : PAddr :=
  match l with
  | .indexed => BitVec.ofNat 64 j - BitVec.ofNat 64 used
  | _ => BitVec.ofNat 64 j

def Loop.frame (l : Loop) (src : Storage) (s : Model) (j used total : Nat) (last : Value) : Model :=
  {s with regs := l.setup s.regs total |>.set l.counter (.lit (l.index used))
    |>.set l.cursor (src.address (l.base j used)) |>.set l.dst last}

def Loop.scratch (l : Loop) (total used : Nat) (last : Value) : Value :=
  match l with
  | .child pad => .lit (pad + BitVec.ofNat 64 total + 4 + Node.Name.count used + (-5))
  | _ => last

inductive Result where
  | hit (distance : Nat) (value : BitVec 8)
  | miss (last : BitVec 8)
  deriving DecidableEq, Repr

def Result.bump : Result → Result
  | .hit n x => .hit (n+1) x
  | .miss x => .miss x

def search (data : Bytes) (test : BitVec 8 → Bool) (j : Nat) : Nat → Result
  | 0 => .miss 0
  | n+1 =>
    let x := data j
    if test x then .hit 0 x
    else if n = 0 then .miss x
    else (search data test (j+1) n).bump

def Result.bytes (left : Nat) : Result → Nat
  | .hit n _ => n+1
  | .miss _ => left

def Result.blocks (left : Nat) : Result → Nat
  | .hit n _ => 2*n+1
  | .miss _ => 2*left

def Loop.finish (l : Loop) (src : Storage) (s : Model) (j used total left : Nat) : Result → PAddr × Model
  | .hit n x => (l.hit,l.frame src s (j+n) (used+n) total (.lit (l.decode.word x)))
  | .miss x => (l.miss,l.frame src s (j+left) (used+left) total
      (l.scratch total (total-1) (.lit (l.decode.word x))))

end M0.Runtime.Reloc.Family.Queries.ByteScan
