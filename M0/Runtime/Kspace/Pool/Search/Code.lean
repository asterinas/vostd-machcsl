import M0.Runtime.Kspace.Pool.Search.Spec
import M0.Runtime.Metadata.Steps

/-! The local and global instantiations differ in three bounds and the
offset to the final list. Check each operand against decoded ELF sites
at the link boundary. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL M0.Early

def bound (n : Nat) := BitVec.ofNat 12 (n-1)
def lastOff (n : Nat) := BitVec.ofNat 12 (32*(n-1))

def firstOps (p : PAddr) (n : Nat) : List Instruction :=
  [⟨p+0x188,p+0x18a,.core (.simple (.addi 11 0 (bound n)))⟩,
   ⟨p+0x18a,p+0x18e,.core (.simple (.branch .BLTU 11 9 0x36))⟩,
   ⟨p+0x18e,p+0x192,.core (.simple (.slli 13 9 5))⟩,
   ⟨p+0x192,p+0x196,.core (.simple (.add 12 10 13))⟩,
   ⟨p+0x196,p+0x198,.load .ld 11 12 16⟩,
   ⟨p+0x198,p+0x19a,.core (.simple (.add 18 0 9))⟩,
   ⟨p+0x19a,p+0x19e,.core (.simple (.branch .BNE 11 0 (-0x16c)))⟩]

def checkOps (p : PAddr) (n : Nat) : List Instruction :=
  [⟨p+0x19e,p+0x1a2,.core (.simple (.addi 11 0 (lastOff n)))⟩,
   ⟨p+0x1a2,p+0x1a6,.core (.simple (.branch .BEQ 13 11 0x1e))⟩]

def setupOps (p : PAddr) (n : Nat) : List Instruction :=
  [⟨p+0x1a6,p+0x1aa,.core (.simple (.addi 11 13 (-lastOff n)))⟩,
   ⟨p+0x1aa,p+0x1ae,.core (.simple (.addi 12 12 48))⟩,
   ⟨p+0x1ae,p+0x1b0,.core (.simple (.add 14 0 9))⟩]

def probeOps (p : PAddr) : List Instruction :=
  [⟨p+0x1b0,p+0x1b2,.load .ld 13 12 0⟩,
   ⟨p+0x1b2,p+0x1b4,.core (.simple (.branch .BNE 13 0 0x30))⟩]

def advanceOps (p : PAddr) : List Instruction :=
  [⟨p+0x1b4,p+0x1b8,.core (.simple (.addi 11 11 32))⟩,
   ⟨p+0x1b8,p+0x1bc,.core (.simple (.addi 12 12 32))⟩,
   ⟨p+0x1bc,p+0x1be,.core (.simple (.addi 14 14 1))⟩,
   ⟨p+0x1be,p+0x1c0,.core (.simple (.branch .BNE 11 0 (-14)))⟩]

def acceptOps (p : PAddr) (n : Nat) : List Instruction :=
  [⟨p+0x1e2,p+0x1e4,.core (.simple (.addi 11 0 (bound (n-1))))⟩,
   ⟨p+0x1e4,p+0x1e8,.core (.simple (.addi 18 14 1))⟩,
   ⟨p+0x1e8,p+0x1ec,.core (.simple (.branch .BGEU 11 14 (-0x1ba)))⟩]

structure Linked (p : PAddr) (n : Nat) (c : Code) : Prop where
  small : n ≤ 32
  first : c.first.map Site.instruction = firstOps p n
  check : c.check.map Site.instruction = checkOps p n
  setup : c.setup.map Site.instruction = setupOps p n
  probe : c.probe.map Site.instruction = probeOps p
  advance : c.advance.map Site.instruction = advanceOps p
  empty : (emptyPC p).toNat % 2 = 0
  found : (foundPC p).toNat % 2 = 0
  loop : (p+0x1b0).toNat % 2 = 0
  accept : (p+0x1e2).toNat % 2 = 0

/-- A client that proves every checked bucket empty does not need code
ownership of the success continuation. -/
def Accept (p : PAddr) (c : Code) (req n k : Nat) :=
  req < k → k < n → c.accept.map Site.instruction = acceptOps p n

end M0.Runtime.Kspace.Pool.Search
