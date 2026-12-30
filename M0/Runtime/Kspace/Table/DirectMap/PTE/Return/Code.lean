import M0.Runtime.Kspace.Table.DirectMap.PTE.Write

namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL M0.Early

def entry := Write.exitPC
def past := rv_pc% KA.pteReplace [206]
def sites := rv_sites% KA.tableInstallSnapshot [entry,past]
def rows := code sites

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
