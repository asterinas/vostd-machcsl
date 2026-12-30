import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Code

/-! Decode and repack the untracked page item for pteFromRepr.
The old entry is already tagged vacant at this point. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL M0.Early

def entry := Count.exitPC
def readPC := rv_pc% KA.pteReplace [143]
def savePC := rv_pc% KA.pteReplace [150]
def stagePC := rv_pc% KA.pteReplace [152]
def tablePC := rv_pc% KA.pteReplace [158]
def absentPC := rv_pc% KA.pteReplace [168]
def trackedPC := rv_pc% KA.pteReplace [170]
def recoverPC := rv_pc% KA.pteReplace [178]
def pagePC := rv_pc% KA.pteReplace [180]
def packPC := rv_pc% KA.pteReplace [182]
def argPC := rv_pc% KA.pteReplace [186]
def callPC := rv_pc% KA.pteReplace [187]
def returnPC := rv_pc% KA.pteReplace [189]
def exitPC := KA.pteFromRepr

def test := rv_sites% KA.tableInstallSnapshot [entry,readPC]
def fetch := rv_sites% KA.tableInstallSnapshot [readPC,savePC]
def save := rv_sites% KA.tableInstallSnapshot [savePC,stagePC]
def stage := rv_sites% KA.tableInstallSnapshot [stagePC,tablePC]
def recover := rv_sites% KA.tableInstallSnapshot [recoverPC,pagePC]
def page := rv_sites% KA.tableInstallSnapshot [pagePC,packPC]
def pack := rv_sites% KA.tableInstallSnapshot [packPC,argPC]
def call := rv_sites% KA.tableInstallSnapshot [argPC,returnPC]

def decode := (test ++ fetch) ++ save
def unpack := stage ++ recover
def finish := (page ++ pack) ++ call
def sites := (decode ++ unpack) ++ finish
def rows := code sites

theorem size : rows.length = 29 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
