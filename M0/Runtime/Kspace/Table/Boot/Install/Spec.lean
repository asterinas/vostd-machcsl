import M0.Runtime.Kspace.Table.Boot.Additional
import M0.Runtime.Kspace.Table.Cursor.Entry
import M0.Runtime.Kspace.Table.DirectMap.Replace.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Client
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address
import M0.Runtime.Kspace.Table.DirectMap.PTE.Write
import MachCSL.Binary.Bind

/-! Install an untracked leaf in a zero slot of a locked child. The
page may already contain other mappings. The initial descriptor count
is independent of the chosen index and the address of the new leaf. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

def rows := (leafRows ++ PageEntry.rows) ++ storeRows

structure Ready (b : BootConfig) (s : State) (a pa word : PAddr) (i : Nat) (n : BitVec 16)
    (f : Bytes) : Prop where
  call : DirectMap.Replace.Ready s a cursorDepth b.limit (direct pa)
  request : DirectMap.Enter.Request s.mem cursorDepth b.limit pa
  held : Cursor.Lock.Held b s.mem a b.limit
  count : Report.Word s.mem (Slot.pa b a 0) 2 n
  region : Memset.Region b.ram a 4096
  index : DirectMap.Check.shiftedAt b.limit (direct pa) &&& 511 = Enter.ord i
  bound : i < 512
  empty : Enter.selected f i = 0
  isa : DirectMap.PTE.Encode.ISA s.mem word b.harts
  check : Borrow.Encode.guardMask &&& pa = 0

def Prepared (b : BootConfig) (s t : State) (a pa : PAddr) (i : Nat) (n : BitVec 16) :=
  ∃ u v, DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i ∧
    Vacant.Post b u v a cursorDepth (.large (DirectMap.first b.limit)) 0 n i ∧ Item.Post v t cursorDepth (.large (DirectMap.first b.limit)) pa

def Encoded (b : BootConfig) (s t : State) (a pa word : PAddr) (i : Nat) (n : BitVec 16) :=
  ∃ u, Prepared b s u a pa i n ∧ PageEntry.Post u t pa (Leaf.byte word)

def Post (b : BootConfig) (s t : State) (a pa word : PAddr) (i : Nat) (n : BitVec 16) :=
  ∃ u, Encoded b s u a pa word i n ∧ Address.Post u t a i

def page (f : Bytes) (i : Nat) (pa word : PAddr) (exec : Bool := false) :=
  Write.updated f i (PageEntry.value pa (Leaf.byte word) exec)

/- The callee of replace_cur_entry needs the live descriptor, the
request bytes and the previously read PTE. It does not inspect the
higher-level guards or depend on the RAM limit to choose a level. -/
namespace Insert

def rows := ((Vacant.rows ++ Item.rows) ++ PageEntry.rows) ++ storeRows

structure Ready (b : BootConfig) (s : State) (a : PAddr) (l : DirectMap.Page)
    (pa word : PAddr) (i : Nat) (n : BitVec 16) (va : PAddr := direct pa) (exec : Bool := false) : Prop where
  vacant : Vacant.Ready b s a cursorDepth l 0 n pa i va exec
  isa : DirectMap.PTE.Encode.ISA s.mem word b.harts
  check : Borrow.Encode.guardMask &&& pa = 0
  region : Memset.Region b.ram a 4096
  bound : i < 512

def Prepared (b : BootConfig) (s t : State) (a : PAddr) (l : DirectMap.Page)
    (pa : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) :=
  ∃ v, Vacant.Post b s v a cursorDepth l 0 n i ∧ Item.Post v t cursorDepth l pa exec

def Encoded (b : BootConfig) (s t : State) (a : PAddr) (l : DirectMap.Page)
    (pa word : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) :=
  ∃ u, Prepared b s u a l pa i n exec ∧ PageEntry.Post u t pa (Leaf.byte word) exec

def Post (b : BootConfig) (s t : State) (a : PAddr) (l : DirectMap.Page)
    (pa word : PAddr) (i : Nat) (n : BitVec 16) (exec : Bool := false) :=
  ∃ u, Encoded b s u a l pa word i n exec ∧ Address.Post u t a i

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (l : DirectMap.Page)
    (pa word : PAddr) (i : Nat) (n : BitVec 16) (f : Bytes) (exec : Bool := false) : Binary.Contract GF where
  entry := KA.pteReplace
  exitPC := Write.exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post b s t a l pa word i n exec⌝ ∗ t.own cpu ∗
    block a 4096 (page f i pa word exec)

end Insert

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a pa word : PAddr) (i : Nat) (n : BitVec 16)
    (f : Bytes) : Binary.Contract GF where
  entry := KA.replaceEntry
  exitPC := Write.exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post b s t a pa word i n⌝ ∗
    t.own cpu ∗ block a 4096 (page f i pa word)

end M0.Runtime.Kspace.Table.Boot.Install
