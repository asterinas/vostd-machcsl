import M0.Runtime.Metadata.Borrow.Encode.Code

/-! The leaf variant of from_repr shares the first six instructions
with the pointer variant. Bit 4 of the ISA byte selects whether the
caller receives a PTE with the accessed and dirty bits already set. -/
namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL M0.Early
open Update (fromReprPC)

def start := fromReprPC + 66
def compute := start + 36
def preset := start + 96
def clear := start + 102
def merge := start + 104
def check := start + 186

def snapshot : Binary.Snapshot :=
  [⟨start.toNat,134,0xd51702b68d634591c29500f766330ff676930056e7b38f5d011867b38f5d4285a0110c1002930003056300e2f8930c08f8130108731300765293005658930307f793100777132006f69300c6579300e657130066569300b5c8038e558e5906c207220d079c630230000f480901058783650800354683002547030015460363e585930002b597⟩,
   ⟨check.toNat,34,0x85178082014160a28d518d6d81b18109ffc005b7e1a9e02e8de93ff5859315da55fd⟩]

def select := Encode.sites.take 6
def input : List Site := rv_sites% snapshot [start,compute]
def logic : List Site := rv_sites% snapshot [compute,preset]
def setAD : List Site := rv_sites% snapshot [preset,clear]
def noAD : List Site := rv_sites% snapshot [clear,merge]
def flags : List Site := rv_sites% snapshot [merge,start+132]
def finish : List Site := rv_sites% snapshot [check,check+32]

def pathAD (ad : Bool) := if ad then setAD else noAD

def sites (ad : Bool) :=
  select ++ input ++ logic ++ pathAD ad ++ flags ++ finish

def extra := Early.code (input ++ logic ++ setAD ++ noAD ++ flags ++ finish)
def rows := Early.code select ++ extra

theorem size : rows.length = 59 ∧ extra.length = 53 ∧ (rows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Borrow.PageEntry
