import M0.Certificates.Family.Queries.ByteScan.Spec

/-! Link the guarded memcmp in the device-tree parser. Either input
may be a DTB slice or an address in the read-only image. The loaded
registers retain the last pair even after an early mismatch. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteCompare
open MachCSL M0.Early Allocation.Processors ByteScan

structure Input where
  src : Storage
  pos : Nat

def Input.atOffset (p : Input) (n : Nat) : Input := {p with pos := p.pos+n}
def Input.addr (p : Input) := p.src.address (BitVec.ofNat 64 p.pos)
def Input.byte (p : Input) (d : Data) := p.src.text d p.pos

inductive Result where
  | equal (last : BitVec 8)
  | different (offset : Nat) (x y : BitVec 8)

def Result.bump : Result → Result
  | .different i x y => .different (i+1) x y
  | .equal x => .equal x

def search (d : Data) (p q : Input) : Nat → Result
  | 0 => .equal 0
  | n+1 =>
    let x := p.byte d
    let y := q.byte d
    if x ≠ y then .different 0 x y
    else if n = 0 then .equal x
    else (search d (p.atOffset 1) (q.atOffset 1) n).bump

def Result.bytes (n : Nat) : Result → Nat
  | .different i .. => i+1
  | .equal _ => n

def Result.blocks (n : Nat) : Result → Nat
  | .different i .. => 2 * i + 2
  | .equal _ => 2*n+1

def count (pc : PAddr) (blocks : Nat) :=
  if pc == KA.memcmp then blocks+1 else blocks

def frame (s : Model) (p q : Input) (n : Nat) (ret : PAddr) : Model :=
  {s with regs := s.regs |>.set 1 (.lit ret) |>.set 10 p.addr |>.set 11 q.addr
    |>.set 12 (.lit (Ascii.idx n))}

def pair (s : Model) (x y : BitVec 8) : Model :=
  {s with regs := s.regs |>.set 13 (.lit (Load.lbu.extend x)) |>.set 14 (.lit (Load.lbu.extend y))}

def answer (s : Model) (z : PAddr) := {s with regs := s.regs.set 10 (.lit z)}

def finish (s : Model) (p q : Input) (n : Nat) (ret : PAddr) : Result → Model
  | .different i x y =>
    answer (pair (frame s (p.atOffset i) (q.atOffset i) (n - i) ret) x y) (Compare.delta x y)
  | .equal x =>
    let t := frame s (p.atOffset n) (q.atOffset n) 0 ret
    answer (if n = 0 then t else pair t x x) 0

end M0.Runtime.Reloc.Family.Queries.ByteCompare
