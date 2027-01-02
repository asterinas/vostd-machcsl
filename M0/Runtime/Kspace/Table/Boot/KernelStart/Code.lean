import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Code
import M0.Runtime.Kspace.Table.Boot.KernelMap.Args.Code
import M0.Runtime.Kspace.Table.Largest.Next.Code
import M0.Runtime.Kspace.Table.DirectMap.Loop.Code

/-! Locations unique to the third mapping loop. The allocator, cursor,
iterator and replacement routine already occur in earlier windows. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open M0.Early

def call := rv_sites% KA.tableKernelSnapshot
  [rv_pc% KA.initKernelTable [462], rv_pc% KA.initKernelTable [465]]
def checks :=
  (rv_sites% KA.tableKernelSnapshot [rv_pc% KA.initKernelTable [465],rv_pc% KA.initKernelTable [467]]) ++
  (rv_sites% KA.tableKernelSnapshot [rv_pc% KA.initKernelTable [470],rv_pc% KA.initKernelTable [472]]) ++
  (rv_sites% KA.tableKernelSnapshot [rv_pc% KA.initKernelTable [475],rv_pc% KA.initKernelTable [477]]) ++
  (rv_sites% KA.tableKernelSnapshot [rv_pc% KA.initKernelTable [480],rv_pc% KA.initKernelTable [482]])

def restorePC := rv_pc% KA.initKernelTable [531]
def restore := rv_sites% KA.tableKernelSnapshot [restorePC,rv_pc% KA.initKernelTable [544]]

def extra := DescriptorMap.Regions.kernelRows ++ Cursor.Copy.Call.kernel.rows ++
  KernelMap.Args.rows ++ Largest.Next.rowsAt .kernel ++ code (DirectMap.Loop.testAt .kernel) ++
  code call ++ code checks ++ code restore

end M0.Runtime.Kspace.Table.Boot.KernelStart
