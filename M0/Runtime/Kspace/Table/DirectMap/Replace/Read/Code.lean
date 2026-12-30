import M0.Code.TableReplaceImage
import M0.Runtime.Kspace.Table.DirectMap.Check.Code

/-! The replacement routine checks the guard again and loads the
old PTE. Its receiver and output pointer arrive in distinct registers. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL M0.Early

def entry := rv_pc% KA.replaceEntry [8]
def guardPC := rv_pc% KA.replaceEntry [15]
def amountPC := rv_pc% KA.replaceEntry [19]
def shiftPC := rv_pc% KA.replaceEntry [22]
def indexPC := rv_pc% KA.replaceEntry [23]
def addressPC := rv_pc% KA.replaceEntry [28]
def loadPC := rv_pc% KA.replaceEntry [31]
def exitPC := rv_pc% KA.replaceEntry [32]

def locate := rv_sites% KA.tableReplaceSnapshot [entry,guardPC]
def fetch := rv_sites% KA.tableReplaceSnapshot [guardPC,amountPC]
def amount := rv_sites% KA.tableReplaceSnapshot [amountPC,shiftPC]
def shift := rv_sites% KA.tableReplaceSnapshot [shiftPC,indexPC]
def index := rv_sites% KA.tableReplaceSnapshot [indexPC,addressPC]
def address := rv_sites% KA.tableReplaceSnapshot [addressPC,loadPC]
def load := rv_sites% KA.tableReplaceSnapshot [loadPC,exitPC]

def setup := locate ++ fetch
def select := (amount ++ shift) ++ (index ++ address)
def sites := (setup ++ select) ++ load
def rows := code sites

theorem size : rows.length = 24 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
