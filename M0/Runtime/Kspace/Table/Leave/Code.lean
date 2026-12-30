import M0.Runtime.Kspace.Table.Advance.Spec
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! The final root guard is released once, followed by dec_guard_count
and the nine saved registers of the 112-byte constructor frame. -/
namespace M0.Runtime.Kspace.Table.Leave
open MachCSL M0.Early Metadata

def entry := Advance.donePC
def callPC := Unlock.exitPC .root
def resumePC := rv_pc% KA.newKernelTable [84]
def popPC := rv_pc% KA.newKernelTable [85]

def readRoot := rv_sites% KA.tableLoopSnapshot [entry,Unlock.entry .root]
def call := rv_sites% KA.tableLoopSnapshot [callPC,resumePC]
def pass := rv_sites% KA.tableLoopSnapshot [resumePC,popPC]
def pop := rv_sites% KA.tableLoopSnapshot [popPC,Advance.nonePC]
def before := code readRoot ++ Unlock.rows .root ++ code call
def extra := before ++ code (pass ++ pop)
def rows := before ++ Borrow.Guard.releaseRows ++ code (pass ++ pop)

theorem size : extra.length = 17 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Leave
