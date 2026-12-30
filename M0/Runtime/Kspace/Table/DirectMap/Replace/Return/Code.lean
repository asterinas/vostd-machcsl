import M0.Code.TableReplacedImage
import M0.Runtime.Kspace.Table.DirectMap.Replace.Code

/-! Dispatch the absent-entry result to the empty return variant.
Neither the present-item arm nor the old-subtree arm executes. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Return
open MachCSL M0.Early

def entry := Replace.returnPC
def mergePC := rv_pc% KA.replaceEntry [44]
def oldPC := rv_pc% KA.replaceEntry [48]
def treePC := rv_pc% KA.replaceEntry [55]
def emptyPC := rv_pc% KA.replaceEntry [81]
def restorePC := rv_pc% KA.replaceEntry [83]
def past := rv_pc% KA.replaceEntry [91]

def test := rv_sites% KA.tableReplacedSnapshot [entry,mergePC]
def choose := rv_sites% KA.tableReplacedSnapshot [mergePC,oldPC]
def empty := rv_sites% KA.tableReplacedSnapshot [emptyPC,restorePC]
def restore := rv_sites% KA.tableReplacedSnapshot [restorePC,past]
def sites := ((test ++ choose) ++ empty) ++ restore
def rows := code sites

theorem size : rows.length = 18 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Replace.Return
