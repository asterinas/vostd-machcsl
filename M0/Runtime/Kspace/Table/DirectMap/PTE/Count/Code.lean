import M0.Code.TableInstallImage
import M0.Code.TableReplaceImage
import M0.Code.Project
import M0.Runtime.Early.EarlyDecode

/-! An absent old entry yields tag four. A nonempty replacement
then increments the table's 16-bit occupied-entry count. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL M0.Early

def entry := rv_pc% KA.pteReplace [64]
def missPC := rv_pc% KA.pteReplace [67]
def presentPC := rv_pc% KA.pteReplace [72]
def loadPC := rv_pc% KA.pteReplace [137]
def incPC := rv_pc% KA.pteReplace [138]
def storePC := rv_pc% KA.pteReplace [139]
def exitPC := rv_pc% KA.pteReplace [140]

def probe := rv_sites% KA.tableInstallSnapshot [entry,missPC]
def result := rv_sites% KA.tableInstallSnapshot [missPC,presentPC]
def load := rv_row% KA.tableInstallSnapshot [loadPC]
def inc := rv_sites% KA.tableInstallSnapshot [incPC,storePC]
def store := rv_row% KA.tableInstallSnapshot [storePC]

def prepare := probe ++ result
def counterRows := [(loadPC,load)] ++ code inc ++ [(storePC,store)]
def rows := code prepare ++ counterRows

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
