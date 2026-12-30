import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Code

/-! The replacement callee spills six registers before loading the
old PTE. It passes the live guard, old word and index by reference. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL M0.Early

def entry := KA.replaceEntry
def savePC := rv_pc% KA.replaceEntry [1]
def movePC := rv_pc% KA.replaceEntry [7]
def fieldPC := Read.exitPC
def argsPC := rv_pc% KA.replaceEntry [36]
def callPC := rv_pc% KA.replaceEntry [38]
def returnPC := rv_pc% KA.replaceEntry [40]
def exitPC := KA.pteReplace

def spills := rv_sites% KA.tableReplaceSnapshot [entry,movePC]
def move := rv_sites% KA.tableReplaceSnapshot [movePC,Read.entry]
def prologue := spills ++ move
def fields := rv_sites% KA.tableReplaceSnapshot [fieldPC,argsPC]
def args := rv_sites% KA.tableReplaceSnapshot [argsPC,returnPC]
def pass := fields ++ args
def rows := (code prologue ++ Read.rows) ++ code pass

theorem size : rows.length = 40 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Replace
