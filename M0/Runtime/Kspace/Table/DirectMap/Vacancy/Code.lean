import M0.Runtime.Kspace.Table.DirectMap.Down.Code
import M0.Runtime.Kspace.Table.AllocEntry.Code

/-! Inspect the selected slot before preparing the borrowed entry.
The occupied case leaves the common path at the tag test. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Vacancy
open MachCSL M0.Early

def entry := Down.exitPC
def savePC := rv_pc% KA.cursorMap [120]
def vacantPC := rv_pc% KA.cursorMap [126]
def callPC := rv_pc% KA.cursorMap [129]
def resumePC := rv_pc% KA.cursorMap [131]
def occupiedPC := rv_pc% KA.cursorMap [140]
def exitPC := AllocEntry.entry

def fetch := rv_sites% KA.tableDownSnapshot [entry,savePC]
def save := rv_sites% KA.tableDownSnapshot [savePC,vacantPC]
def invoke := rv_sites% KA.tableDownSnapshot [vacantPC,resumePC]
def rows := code fetch ++ code (save ++ invoke)

theorem size : rows.length = 12 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Vacancy
