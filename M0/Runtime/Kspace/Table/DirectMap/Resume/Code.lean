import M0.Code.TableResumeImage
import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Code
import M0.Runtime.Kspace.Table.DirectMap.Check.Code

/-! Resume CursorMut::map with a newly allocated child. Only a request
at the new level takes the final jump to the leaf selector. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Resume
open MachCSL M0.Early

def entry := Vacancy.resumePC
def slotPC := rv_pc% KA.cursorMap [173]
def testPC := rv_pc% KA.cursorMap [97]
def leafPC := rv_pc% KA.cursorMap [100]

def lower := rv_sites% KA.tableResumeSnapshot [entry,rv_pc% KA.cursorMap [139]]
def update := rv_sites% KA.tableResumeSnapshot [slotPC,rv_pc% KA.cursorMap [181]]
def test := rv_sites% KA.tableResumeSnapshot [testPC,leafPC]
def leaf := rv_sites% KA.tableResumeSnapshot [leafPC,rv_pc% KA.cursorMap [101]]
def prefixSites := (lower ++ update) ++ test
def sites := prefixSites ++ leaf
def rows := code sites

theorem size : rows.length = 20 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Resume
