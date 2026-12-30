import M0.Runtime.Kspace.Table.Cursor.New.Code

/-! Copy the four lock records into the caller-provided cursor.
The remaining fields describe the caller and its direct-map range. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL M0.Early

def entry := rv_pc% KA.cursorNew [263]
def tokenPC := rv_pc% KA.cursorNew [271]
def locationPC := rv_pc% KA.cursorNew [273]
def bytesPC := rv_pc% KA.cursorNew [278]
def restorePC := rv_pc% KA.cursorNew [280]

def copy := rv_sites% KA.tableCursorSnapshot [entry,tokenPC]
def token := rv_sites% KA.tableCursorSnapshot [tokenPC,locationPC]
def location := rv_sites% KA.tableCursorSnapshot [locationPC,bytesPC]
def levels := rv_sites% KA.tableCursorSnapshot [bytesPC,restorePC]
def restore := rv_sites% KA.tableCursorSnapshot [restorePC,rv_pc% KA.cursorNew [295]]
def sites := ((copy ++ token) ++ (location ++ levels)) ++ restore
def rows := code sites

theorem size : rows.length = 32 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.New.Return
