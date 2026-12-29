import M0.Code.MetadataImage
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

def more := rv_sites% KA.metadataSnapshot [nextPC,loopPC]
def test := rv_sites% KA.metadataSnapshot [loopPC,testPC]
def load := rv_sites% KA.metadataSnapshot [testPC,dispatchPC]
def initial := rv_sites% KA.metadataSnapshot [firstPC,firstPC+10]
def fields := rv_sites% KA.metadataSnapshot [fieldsPC,fieldsPC+22]
def dispatch := rv_sites% KA.metadataSnapshot [dispatchPC,dispatchPC+14]

def read (first : Bool) := if first then initial ++ fields else load
def header := test ++ (load ++ (initial ++ fields))
def sites := header ++ dispatch
def allSites := more ++ sites
def rows := Early.code allSites

theorem size : rows.length = 26 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Mark.Select
