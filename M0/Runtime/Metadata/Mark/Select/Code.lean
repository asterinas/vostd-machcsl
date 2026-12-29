import M0.Runtime.Metadata.Mark.Start.Code

/-! The last entry is usable on a validated boot layout. Its tag takes
the short initial path. Later iterations inspect all remaining records,
including the optional prefix below RAM. -/
namespace M0.Runtime.Metadata.Mark.Select
open MachCSL M0.Early M0.Bare Start

def nextPC := loopPC - 6
def testPC := loopPC + 4
def dispatchPC := loopPC + 28
def firstPC := loopPC + 70
def fieldsPC := loopPC + 96

def window : Binary.Snapshot :=
  [⟨nextPC.toNat,50,0xb50385026108954a050eff8545038ab612c77b63962eecc4b703ff0ab603fe8ab5838556fe8a8693c1318905148a89634505⟩,
   ⟨firstPC.toNat,10,0x00b9ea63ff8545838556⟩,
   ⟨fieldsPC.toNat,22,0xfac765e3962eecc4b703ff053603fe853583fe850693⟩]

def more := rv_sites% window [nextPC,loopPC]
def test := rv_sites% window [loopPC,testPC]
def load := rv_sites% window [testPC,dispatchPC]
def initial := rv_sites% window [firstPC,firstPC+10]
def fields := rv_sites% window [fieldsPC,fieldsPC+22]
def dispatch := rv_sites% window [dispatchPC,dispatchPC+14]

def read (first : Bool) := if first then initial ++ fields else load
def header := test ++ (load ++ (initial ++ fields))
def sites := header ++ dispatch
def allSites := more ++ sites
def rows := Early.code allSites

theorem size : rows.length = 26 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Mark.Select
