import M0.Code.TableEntryImage
import M0.Runtime.Kspace.Table.DirectMap.Code

/-! Select the retained guard, calculate the PTE address and branch
on its valid bit before replacing the entry. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL M0.Early

def entry := rv_pc% KA.cursorMap [46]
def readPC := rv_pc% KA.cursorMap [51]
def shiftPC := rv_pc% KA.cursorMap [56]
def indexPC := rv_pc% KA.cursorMap [57]
def loadPC := rv_pc% KA.cursorMap [63]
def testPC := rv_pc% KA.cursorMap [64]
def vacantPC := rv_pc% KA.cursorMap [66]
def presentPC := rv_pc% KA.cursorMap [320]

def select := rv_sites% KA.tableEntrySnapshot [entry,readPC]
def read := rv_sites% KA.tableEntrySnapshot [readPC,shiftPC]
def shift := rv_sites% KA.tableEntrySnapshot [shiftPC,indexPC]
def index := rv_sites% KA.tableEntrySnapshot [indexPC,loadPC]
def load := rv_sites% KA.tableEntrySnapshot [loadPC,testPC]
def test := rv_sites% KA.tableEntrySnapshot [testPC,vacantPC]

def setup := (select ++ read) ++ shift
def inspect := (index ++ load) ++ test
def sites := setup ++ inspect
def rows := code sites

theorem size : rows.length = 20 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Check
