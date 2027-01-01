import M0.Code.TableDescriptorImage
import M0.Runtime.Kspace.Table.DirectMap.Drop.Code

/-! Cursor drop and the four following empty-tag checks use the same
instructions at the two iterator exits, with separate call sites. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL M0.Early

def entry := rv_pc% KA.initKernelTable [300]
def callPC := rv_pc% KA.initKernelTable [301]
def returnPC := rv_pc% KA.initKernelTable [303]
def call := rv_sites% KA.tableDescriptorSnapshot [entry,returnPC]
def rows := code call ++ DirectMap.Drop.bodyRows

def nextPC := rv_pc% KA.initKernelTable [323]

def checks :=
  (rv_sites% KA.tableDescriptorSnapshot [returnPC,rv_pc% KA.initKernelTable [305]]) ++
  (rv_sites% KA.tableDescriptorSnapshot [rv_pc% KA.initKernelTable [308],rv_pc% KA.initKernelTable [310]]) ++
  (rv_sites% KA.tableDescriptorSnapshot [rv_pc% KA.initKernelTable [313],rv_pc% KA.initKernelTable [315]]) ++
  (rv_sites% KA.tableDescriptorSnapshot [rv_pc% KA.initKernelTable [318],rv_pc% KA.initKernelTable [320]])

def extra := code call ++ code checks

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
