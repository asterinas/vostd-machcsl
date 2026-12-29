import M0.Runtime.Metadata.Borrow.PageEntry.Code
import M0.Runtime.Metadata.Borrow.Descend.Code

/-! The loop advances its page index before constructing the leaf.
The terminal branch is taken after SD when the index reaches the bound. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL M0.Early

def entry := Descend.exitPC .last
def storePC := entry + 22
def back := storePC + 2
def done := back + 2 + 0x3b8

def snapshot : Binary.Snapshot :=
  [⟨entry.toNat,32,0x65063aaa0c637542e0080d0080e70000b097458510a8f8ced4aa654299e20a05⟩]

def args : List Site := rv_sites% snapshot [entry,storePC]
def store : List Site := rv_sites% snapshot [storePC,back]
def test : List Site := rv_sites% snapshot [back,entry+30]

def rows := Early.code args ++ PageEntry.rows ++ Early.code store ++ Early.code test
def extra := Early.code args ++ PageEntry.extra ++ Early.code store ++ Early.code test

theorem size : rows.length = 71 ∧ extra.length = 65 ∧ (rows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Borrow.Leaf
