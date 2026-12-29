import M0.Code.MetadataImage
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
  | .middle => rv_pc% KA.bootBorrow [342]
  | .last => rv_pc% KA.bootBorrow [268]

def amoPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [206]
  | .middle => rv_pc% KA.bootBorrow [381]
  | .last => rv_pc% KA.bootBorrow [307]

def lowPC : Level → PAddr
  | .root => rv_pc% KA.bootBorrow [211]
  | .middle => rv_pc% KA.bootBorrow [386]
  | .last => rv_pc% KA.bootBorrow [312]

def test : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [request .root,rv_pc% KA.bootBorrow [169]]
  | .middle => rv_sites% KA.metadataSnapshot [request .middle,rv_pc% KA.bootBorrow [344]]
  | .last => rv_sites% KA.metadataSnapshot [request .last,rv_pc% KA.bootBorrow [270]]

def amoRow : Level → Row
  | .root => rv_row% KA.metadataSnapshot [amoPC .root]
  | .middle => rv_row% KA.metadataSnapshot [amoPC .middle]
  | .last => rv_row% KA.metadataSnapshot [amoPC .last]

def check : Level → List Site
  | .root => rv_sites% KA.metadataSnapshot [rv_pc% KA.bootBorrow [207],lowPC .root]
  | .middle => rv_sites% KA.metadataSnapshot [rv_pc% KA.bootBorrow [382],lowPC .middle]
  | .last => rv_sites% KA.metadataSnapshot [rv_pc% KA.bootBorrow [308],lowPC .last]

def lock (l : Level) := Atomic.allocatorUpdate (amoPC l) (amoRow l) 10 21 25
def rowsAt (l : Level) := Early.code (test l) ++ (lock l).rows ++ Early.code (check l)
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 7 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Reserve
