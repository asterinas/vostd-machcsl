import M0.Code.TableInstallImage
import M0.Runtime.Kspace.Table.DirectMap.Replace.Code

/-! Entry::replace for an untracked direct-map item. The request
tag is one. The code checks the page's level before inspecting the
old PTE, even when the old PTE is known to be empty. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL M0.Early

def entry := KA.pteReplace
def savePC := rv_pc% KA.pteReplace [1]
def loadPC := rv_pc% KA.pteReplace [4]
def otherPC := rv_pc% KA.pteReplace [8]
def tagPC := rv_pc% KA.pteReplace [9]
def itemPC := rv_pc% KA.pteReplace [15]
def tablePC := rv_pc% KA.pteReplace [21]
def nonePC := rv_pc% KA.pteReplace [39]
def trackedPC := rv_pc% KA.pteReplace [43]
def flagsPC := rv_pc% KA.pteReplace [52]
def saveItemPC := rv_pc% KA.pteReplace [55]
def saveFlagsPC := rv_pc% KA.pteReplace [57]
def guardPC := rv_pc% KA.pteReplace [60]
def levelPC := rv_pc% KA.pteReplace [61]
def confirmPC := rv_pc% KA.pteReplace [62]
def exitPC := rv_pc% KA.pteReplace [64]
def mismatchPC := rv_pc% KA.pteReplace [206]

def push := rv_sites% KA.tableInstallSnapshot [entry,loadPC]
def load := rv_sites% KA.tableInstallSnapshot [loadPC,otherPC]
def tag := rv_sites% KA.tableInstallSnapshot [tagPC,itemPC]
def item := rv_sites% KA.tableInstallSnapshot [itemPC,tablePC]
def flags := rv_sites% KA.tableInstallSnapshot [flagsPC,saveItemPC]
def saveItem := rv_sites% KA.tableInstallSnapshot [saveItemPC,saveFlagsPC]
def saveFlags := rv_sites% KA.tableInstallSnapshot [saveFlagsPC,guardPC]
def guard := rv_sites% KA.tableInstallSnapshot [guardPC,levelPC]
def level := rv_row% KA.tableInstallSnapshot [levelPC]
def confirm := rv_sites% KA.tableInstallSnapshot [confirmPC,exitPC]

def unpack := (load ++ tag) ++ item
def prepare := ((push ++ unpack) ++ flags) ++ ((saveItem ++ saveFlags) ++ guard)
def rows := (code prepare ++ [(levelPC,level)]) ++ code confirm

theorem size : rows.length = 32 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
