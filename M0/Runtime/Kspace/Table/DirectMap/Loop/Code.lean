import M0.Runtime.Kspace.Table.DirectMap.Code

/-! The loop test shares the selector and call sites with the first iteration. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL M0.Early

def finishedPC := rv_pc% KA.initKernelTable [159]
def test := rv_sites% KA.tableMapSnapshot [returnPC,choosePC]
def rows := code test ++ (selectRows ++ code invoke)
def targetPC (n : PAddr) := if n = 0 then finishedPC else exitPC

end M0.Runtime.Kspace.Table.DirectMap.Loop
