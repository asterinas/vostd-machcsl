import M0.Certificates.Family.Queries.ByteScan.Spec
import M0.DeviceTree.Ascii.Lead

/-! The initial byte loop of fromUtf8 may stop at a non-ASCII byte,
at the next word boundary or exactly at the end of the slice. Its
input can already point part way through a DTB or literal string. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteLead
open MachCSL M0.Early ByteScan

def nonAscii := rv_pc% KA.fromUtf8 [69]

structure Slice where
  src : Storage
  addr : Nat
  size : Nat
  delta : PAddr

def Slice.low (p : Slice) (i : Nat) : PAddr :=
  (p.delta - Ascii.idx i) &&& 7

def Slice.frame (p : Slice) (s : Model) (i : Nat) (tmp : Value) : Model :=
  {s with regs := s.regs |>.set 11 (p.src.address (Ascii.idx p.addr)) |>.set 12 (.lit (Ascii.idx p.size))
    |>.set 14 (.lit p.delta) |>.set 13 (.lit (Ascii.idx i)) |>.set 18 tmp}

structure Result where
  blocks : Nat
  pc : PAddr
  pos : Nat
  tmp : PAddr
  last : Nat

def Result.finish (ans : Result) (p : Slice) (s : Model) :=
  p.frame s ans.pos (.lit ans.tmp)

def search (d : Data) (p : Slice) (i : Nat) : Nat → Result
  | 0 => ⟨0,Ascii.leadPC,i,0,i⟩
  | n+1 =>
    let x := Decode.signed.word (p.src.text d (p.addr + i))
    if x.slt 0 then ⟨1,nonAscii,i,x,i⟩
    else if p.low i == 0 then ⟨2,Ascii.choosePC,i,p.low i,i⟩
    else if n = 0 then ⟨3,Ascii.resultPC,i+1,p.low i,i⟩
    else
      let ans := search d p (i+1) n
      {ans with blocks := ans.blocks+3}

end M0.Runtime.Reloc.Family.Queries.ByteLead
