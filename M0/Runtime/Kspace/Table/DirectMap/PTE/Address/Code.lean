import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Code

/-! Recompute the destination, update the local entry, and execute
the release fence. The store into the page itself is the next PC. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Address
open MachCSL M0.Early

def entry := Item.returnPC
def storePC := rv_pc% KA.pteReplace [200]
def sites := rv_sites% KA.tableInstallSnapshot [entry,storePC]
def rows := code sites

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.PTE.Address
