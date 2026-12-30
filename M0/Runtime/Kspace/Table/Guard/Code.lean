import M0.Code.TableGuardImage
import M0.Runtime.Kspace.Table.Clear.Code
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! Enter the preemption guard, canonicalize the descriptor pointer
again and prepare the call to the page-table frame lock. -/
namespace M0.Runtime.Kspace.Table.Guard
open MachCSL M0.Early Metadata

def entry := Clear.exitPC
def resumePC := rv_pc% KA.newKernelTable [39]
def literalPC := rv_pc% KA.newKernelTable [48]
def callPC := rv_pc% KA.newKernelTable [52]
def returnPC := rv_pc% KA.newKernelTable [54]
def exitPC := KA.rootLock

def enter := rv_sites% KA.tableGuardSnapshot [entry,resumePC]
def setup := rv_sites% KA.tableGuardSnapshot [resumePC,returnPC]
def rows := code enter ++ Borrow.Guard.rows ++ code setup
def extra := code enter ++ code setup

theorem size : extra.length = 17 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Guard
