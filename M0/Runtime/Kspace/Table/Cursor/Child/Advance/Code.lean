import M0.Runtime.Kspace.Table.Cursor.Child.Code

/-! Success returns a guard. Cursor::new releases the parent and
re-enters the optimistic lookup with the new guard in s6. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL M0.Early

def offsetPC := rv_pc% KA.cursorNew [202]
def unlockPC := rv_pc% KA.cursorNew [205]
def loopPC := rv_pc% KA.cursorNew [206]
def heldPC := rv_pc% KA.cursorNew [213]
def blankPC := rv_pc% KA.cursorNew [104]
def probePC := rv_pc% KA.cursorNew [96]

def success := rv_sites% KA.tableCursorSnapshot [afterPC,Find.branchPC]
def offset := rv_sites% KA.tableCursorSnapshot [offsetPC,unlockPC]
def release := rv_row% KA.tableCursorSnapshot [unlockPC]
def loop := rv_sites% KA.tableCursorSnapshot [loopPC,Find.rootPC]
def held := rv_sites% KA.tableCursorSnapshot [heldPC,emptyPC]
def blank := rv_sites% KA.tableCursorSnapshot [blankPC,takePC]
def compare := rv_sites% KA.tableCursorSnapshot [Find.comparePC,probePC]
def locate := rv_sites% KA.tableCursorSnapshot [probePC,Find.loadPC]

def releaseRows := (code (success ++ offset) ++ [(unlockPC,release)]) ++ code loop
def extra := releaseRows ++ code (held ++ blank)

theorem size : extra.length = 18 ∧ (extra.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
