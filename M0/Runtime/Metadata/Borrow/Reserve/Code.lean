import M0.Runtime.Metadata.Borrow.Lookup.Code
import M0.Runtime.AtomicAmo

/-! The compiler inlined the same early allocation at each parent level.
Each site carries its own ELF window and decoded AMO. -/
namespace M0.Runtime.Metadata.Borrow.Reserve
open MachCSL M0.Early M0.Bare

inductive Level where
  | root
  | middle
  | last
  deriving DecidableEq

def request : Level → PAddr
  | .root => Lookup.missPC
  | .middle => Lookup.missPC + 0x21a
  | .last => Lookup.missPC + 0x138

def amoPC (l : Level) := request l + 0x74
def lowPC (l : Level) := request l + 0x86

def snapshot : Binary.Snapshot :=
  [⟨(request .root).toNat,8,0x7522c9257f04b503⟩,
   ⟨(amoPC .root).toNat,20,0xb50336050363008ab503f96d0ff57513459aa52f⟩,
   ⟨(request .middle).toNat,8,0x7522c9257f04b503⟩,
   ⟨(amoPC .middle).toNat,20,0xb50314050e63008ab503f96d0ff57513459aa52f⟩,
   ⟨(request .last).toNat,8,0x7522c9257f04b503⟩,
   ⟨(amoPC .last).toNat,20,0xb50324050763008ab503f96d0ff57513459aa52f⟩]

def test : Level → List Site
  | .root => rv_sites% snapshot [request .root,request .root+6]
  | .middle => rv_sites% snapshot [request .middle,request .middle+6]
  | .last => rv_sites% snapshot [request .last,request .last+6]

def amoRow : Level → Row
  | .root => rv_row% snapshot [amoPC .root]
  | .middle => rv_row% snapshot [amoPC .middle]
  | .last => rv_row% snapshot [amoPC .last]

def check : Level → List Site
  | .root => rv_sites% snapshot [amoPC .root+4,lowPC .root]
  | .middle => rv_sites% snapshot [amoPC .middle+4,lowPC .middle]
  | .last => rv_sites% snapshot [amoPC .last+4,lowPC .last]

def lock (l : Level) := Atomic.allocatorUpdate (amoPC l) (amoRow l) 10 21 25
def rowsAt (l : Level) := Early.code (test l) ++ (lock l).rows ++ Early.code (check l)
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 7 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Reserve
