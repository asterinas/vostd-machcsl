import M0.Code.TableImage
import M0.Runtime.Allocation.Memset.Spec

/-! Read the successful descriptor claim and call the linked memset.
Only the twelve caller instructions are new to the verified image. -/
namespace M0.Runtime.Kspace.Table.Clear
open MachCSL M0.Early Allocation

def entry := rv_pc% KA.newKernelTable [25]
def errorPC := rv_pc% KA.newKernelTable [108]
def callPC := rv_pc% KA.newKernelTable [35]
def exitPC := rv_pc% KA.newKernelTable [37]
def sites := rv_sites% KA.tableSnapshot [entry,exitPC]
def extra := code sites
def rows := extra ++ Memset.rows

theorem size : extra.length = 12 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Clear
