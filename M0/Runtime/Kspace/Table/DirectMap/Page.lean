import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Span

/-! Sizes supported by the Sv48 linear mapping loop. A 4 KiB leaf
has no child table and is outside the recursive DFS depth type. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL M0.Early
open Cursor.Dfs.Start (Depth)

inductive Page where
  | base
  | large (l : Depth)

namespace Page

def level : Page → BitVec 8
  | .base => 1
  | .large l => l.level

def width : Page → Nat
  | .base => 4096
  | .large l => l.width

def word (l : Page) : PAddr := BitVec.ofNat 64 l.width
def tag (l : Page) : PAddr := l.level.setWidth 64
def factor (l : Page) := (l.tag <<< 3) + l.tag
def arg (l : Page) := l.factor + 55
def count (l : Page) := l.arg &&& 63

theorem bytes (l : Page) : l.word.toNat = l.width := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

theorem stride (l : Page) :
    (4096 : PAddr) <<< Sail.BitVec.extractLsb l.arg 5 0 = l.word := by
  cases l with
  | base => decide +kernel
  | large d => exact d.stride

theorem allowed (l : Page) : l.count.ult 52 = true := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

theorem tag_injective {page q : Page} (eq : page.tag = q.tag) : page = q := by
  cases page with
  | base =>
    cases q with
    | base => rfl
    | large j => cases j <;> contradiction
  | large i =>
    cases q with
    | base => cases i <;> contradiction
    | large j => cases i <;> cases j <;> first | rfl | contradiction

end Page
end M0.Runtime.Kspace.Table.DirectMap
