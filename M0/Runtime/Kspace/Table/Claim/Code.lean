import M0.Code.Advance
import M0.Code.TableImage
import M0.Layout.DecodedAddress
import M0.Runtime.Metadata.Claim.Loop

/-! The shared-reference instantiation of MetaSlot::get_from_unused.
The four-instruction compare-exchange reuses the descriptor LR/SC loop. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL M0.Early M0.Mapped

def entry := KA.tableClaim
def boundsPC := rv_pc% KA.tableClaim [7]
def limitPC := rv_pc% KA.tableClaim [11]
def addressPC := rv_pc% KA.tableClaim [14]
def casPC := rv_pc% KA.tableClaim [19]
def prepPC := rv_pc% KA.tableClaim [23]
def wordPC := rv_pc% KA.tableClaim [26]
def halfPC := rv_pc% KA.tableClaim [27]
def methodPC := rv_pc% KA.tableClaim [28]
def modePC := rv_pc% KA.tableClaim [29]
def sharePC := rv_pc% KA.tableClaim [46]
def refPC := rv_pc% KA.tableClaim [48]
def exitPC := rv_pc% KA.tableClaim [49]

def check := rv_sites% KA.tableSnapshot [entry,rv_pc% KA.tableClaim [2]]
def bounds := rv_sites% KA.tableSnapshot [boundsPC,limitPC]
def limit := rv_sites% KA.tableSnapshot [limitPC,addressPC]
def address := rv_sites% KA.tableSnapshot [addressPC,casPC]
def before := check ++ bounds ++ limit ++ address

def loop : Metadata.Claim.Loop where
  pc := casPC
  lr := rv_row% KA.tableSnapshot [casPC]
  check := rv_row% KA.tableSnapshot [rv_pc% KA.tableClaim [20]]
  sc := rv_row% KA.tableSnapshot [rv_pc% KA.tableClaim [21]]
  back := rv_row% KA.tableSnapshot [rv_pc% KA.tableClaim [22]]
  src := 16
  old := 14
  expected := 15
  result := 17
  off := 0x3a

def prep := rv_sites% KA.tableSnapshot [prepPC,wordPC]
def method := rv_addr% KA.tableSnapshot [prepPC,rv_pc% KA.tableClaim [24]]
def word := rv_row% KA.tableSnapshot [wordPC]
def half := rv_row% KA.tableSnapshot [halfPC]
def table := rv_row% KA.tableSnapshot [methodPC]
def mode := rv_sites% KA.tableSnapshot [modePC,rv_pc% KA.tableClaim [30]]
def release := rv_sites% KA.tableSnapshot [sharePC,refPC]
def publish := rv_row% KA.tableSnapshot [refPC]
def leave := rv_sites% KA.tableSnapshot [exitPC,rv_pc% KA.tableClaim [52]]

def fields := [(wordPC,word),(halfPC,half),(methodPC,table)]
def after := code prep ++ fields ++ code (mode ++ release) ++ [(refPC,publish)]
def rows := code before ++ loop.rows ++ after ++ code leave

theorem size : rows.length = 31 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.Claim
