import M0.Code.TableResumeImage
import M0.Runtime.Kspace.Table.DirectMap.Drop.Code

/-! The four option tags are checked after Cursor::drop returns.
An empty tag skips the descriptor load, fence and unlock store. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Empty
open MachCSL M0.Early

def entry := Drop.returnPC
def second := rv_pc% KA.initKernelTable [167]
def third := rv_pc% KA.initKernelTable [172]
def fourth := rv_pc% KA.initKernelTable [177]
def exitPC := rv_pc% KA.initKernelTable [182]

def sites :=
  (rv_sites% KA.tableResumeSnapshot [entry,rv_pc% KA.initKernelTable [164]]) ++
  (rv_sites% KA.tableResumeSnapshot [second,rv_pc% KA.initKernelTable [169]]) ++
  (rv_sites% KA.tableResumeSnapshot [third,rv_pc% KA.initKernelTable [174]]) ++
  (rv_sites% KA.tableResumeSnapshot [fourth,rv_pc% KA.initKernelTable [179]])

def rows := code sites

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Empty
