import M0.Certificates.Family.Queries.ByteScan.Spec

/-! Before comparing an ISA token, extensionInit skips records with
a different key length. Each candidate occupies 32 bytes. A segment
can begin at any record and can stop before the table is exhausted. -/
namespace M0.Runtime.Reloc.Family.Queries.ISARecords
open MachCSL M0.Early

def start := rv_pc% KA.extensionInit [571]
def advancePC := rv_pc% KA.extensionInit [568]
def comparePC := rv_pc% KA.extensionInit [573]
def exhausted := rv_pc% KA.extensionInit [500]

def frame (s : Model) (len ptr left : PAddr) (tmp : Value) : Model :=
  {s with regs := s.regs |>.set 19 (.lit len) |>.set 23 (.lit ptr)
    |>.set 24 (.lit left) |>.set 10 tmp}

structure Result where
  blocks : Nat
  pc : PAddr
  ptr : PAddr
  left : PAddr
  size : PAddr

def Result.finish (ans : Result) (s : Model) (len : PAddr) :=
  frame s len ans.ptr ans.left (.lit ans.size)

def search (read : PAddr → Option PAddr) (len : PAddr) : Nat → PAddr → PAddr → Option Result
  | 0, _, _ => none
  | fuel+1, ptr, left => do
    let size ← read (ptr+(-8))
    if size == len then return ⟨1,comparePC,ptr,left,size⟩
    let rest := left+(-32)
    if rest == 0 then return ⟨2,exhausted,ptr+32,rest,size⟩
    if fuel = 0 then return ⟨2,start,ptr+32,rest,size⟩
    let ans ← search read len fuel (ptr+32) rest
    return {ans with blocks := ans.blocks+2}

def fetchSize [Stack.Window] (d : Data) (cs : Cells) (a : PAddr) : Option PAddr :=
  (fetch d cs .ld (.lit a)).bind Value.literal

end M0.Runtime.Reloc.Family.Queries.ISARecords
