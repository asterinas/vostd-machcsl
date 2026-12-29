import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.PageEntry.Code
import M0.Runtime.Metadata.Borrow.Descend.Code

/-! The loop advances its page index before constructing the leaf.
The terminal branch is taken after SD when the index reaches the bound. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL M0.Early

def entry := Descend.leafPC
def storePC := rv_next% entry [9]
def back := rv_next% storePC [1]
def done := rv_pc% KA.bootBorrow [457]

def args : List Site := rv_sites% KA.metadataSnapshot [entry,storePC]
def store : List Site := rv_sites% KA.metadataSnapshot [storePC,back]
def test : List Site := rv_sites% KA.metadataSnapshot [back,rv_next% back [2]]

def rows := Early.code args ++ PageEntry.rows ++ Early.code store ++ Early.code test
def extra := Early.code args ++ PageEntry.extra ++ Early.code store ++ Early.code test

theorem size : rows.length = 71 ∧ extra.length = 65 ∧ (rows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Borrow.Leaf
