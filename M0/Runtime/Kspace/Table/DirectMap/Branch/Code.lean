import M0.Runtime.Kspace.Table.DirectMap.Check.Code

/-! The empty-PTE path calls replace_cur_entry. The other path
reports the conflicting entry at a distinct Rust call site. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Branch
open MachCSL M0.Early

def replaceCall := rv_pc% KA.cursorMap [69]
def replaceReturn := rv_pc% KA.cursorMap [71]
def diagnostic := rv_addr% KA.tableEntrySnapshot [Check.presentPC,rv_pc% KA.cursorMap [322]]
def infoPC := rv_pc% KA.cursorMap [321]
def location := rv_addr% KA.tableEntrySnapshot [infoPC,rv_pc% KA.cursorMap [323]]
def panicCall := rv_pc% KA.cursorMap [325]
def panicReturn := rv_pc% KA.cursorMap [327]

def replace := rv_sites% KA.tableEntrySnapshot [Check.vacantPC,replaceReturn]
def report := rv_sites% KA.tableEntrySnapshot [Check.presentPC,panicReturn]
def rows := code replace ++ code report

theorem size : rows.length = 12 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Branch
