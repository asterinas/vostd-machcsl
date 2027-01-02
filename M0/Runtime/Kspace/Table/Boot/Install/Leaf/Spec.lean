import M0.Runtime.Kspace.Table.Boot.Linear.LeafInput
import M0.Runtime.Kspace.Table.Boot.Install.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return

/-! One vacant slot at any supported level. The virtual address
identifies the slot. The physical address and ISA word determine the
new PTE. Neither address is derived from the other. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open PadIntegral (Read)

variable {b : BootConfig} {s t u v w y z : State} {a word pa va : PAddr}
    {l : DirectMap.Page} {i : Nat} {n : BitVec 16} {f : Bytes}

def lookupRows := mediumRows ++ Replace.rows
def rows := lookupRows ++ Insert.rows

structure Ready (b : BootConfig) (s : State) (a : PAddr) (l : DirectMap.Page)
    (va pa word : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) : Prop where
  test : Check.ReadyFor s l cursorDepth
  stack : s.regs.get 2 = DirectMap.Enter.sp cursorDepth
  arg : s.regs.get 9 = Stack.addr cursorDepth + 208
  guard : Check.Guard s.mem a cursorDepth l va
  level : Read imageBank s.mem (Stack.addr cursorDepth + 48 + 104) 1 l.level
  frame : Slot.Frame b a
  region : Memset.Region b.ram a 4096
  bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i
  bound : i < 512
  space : Walk.StackSpace s.mem
  request : DirectMap.Enter.RequestFor s.mem cursorDepth l pa exec
  rank : Word s.mem (Slot.pa b a 0 + 3) 1 l.level
  count : Word s.mem (Slot.pa b a 0) 2 n
  isa : PTE.Encode.ISA s.mem word b.harts
  address : Borrow.Encode.guardMask &&& pa = 0

abbrev Visit (w y : State) (l : DirectMap.Page) (va : PAddr) (i : Nat) :=
  Replace.Visit w y callDepth l (Stack.addr cursorDepth + 48) va 0 i

structure Located (b : BootConfig) (s w y : State) (a : PAddr) (l : DirectMap.Page)
    (va pa word : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) : Prop where
  branch : ∃ u, Check.Checked s u l i false ∧ SlotBranch u w
  visit : Visit w y l va i
  input : Insert.Ready b y a l pa word i n va exec

structure Post (b : BootConfig) (s t : State) (a : PAddr) (l : DirectMap.Page)
    (va pa word : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) : Prop where
  trace : ∃ w y, Located b s w y a l va pa word i n exec ∧ Insert.Post b y t a l pa word i n exec

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (l : DirectMap.Page)
    (va pa word : PAddr) (i : Nat) (n : BitVec 16) (f : Bytes) (exec : Bool := false) : Binary.Contract GF where
  entry := Check.entry
  exitPC := PTE.Write.exitPC
  code := rows
  pre := iprop% s.own cpu ∗ block a 4096 f
  post := iprop% ∃ t : State, ⌜Post b s t a l va pa word i n exec⌝ ∗
    t.own cpu ∗ block a 4096 (Install.page f i pa word exec)

end M0.Runtime.Kspace.Table.Boot.Install.Leaf
