import M0.Code.MetadataImage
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

def select := Encode.sites.take 6
def input : List Site := rv_sites% KA.metadataSnapshot [start,compute]
def logic : List Site := rv_sites% KA.metadataSnapshot [compute,preset]
def setAD : List Site := rv_sites% KA.metadataSnapshot [preset,clear]
def noAD : List Site := rv_sites% KA.metadataSnapshot [clear,merge]
def flags : List Site := rv_sites% KA.metadataSnapshot [merge,start+132]
def finish : List Site := rv_sites% KA.metadataSnapshot [check,check+32]

def pathAD (ad : Bool) := if ad then setAD else noAD

def sites (ad : Bool) :=
  select ++ input ++ logic ++ pathAD ad ++ flags ++ finish

def extra := Early.code (input ++ logic ++ setAD ++ noAD ++ flags ++ finish)
def rows := Early.code select ++ extra

theorem size : rows.length = 59 ∧ extra.length = 53 ∧ (rows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Metadata.Borrow.PageEntry
