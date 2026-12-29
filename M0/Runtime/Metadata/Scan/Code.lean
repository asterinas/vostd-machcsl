import M0.Runtime.Metadata.Snapshot.Code
import M0.Runtime.Metadata.Claim.Code

/-! Subtract the descriptor allocation from each consumed interval.
All branch alternatives are drawn from four contiguous ELF windows. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early M0.Bare

def entry := Snapshot.exitPC
def headerPC := entry + 0x20
def freshPC := entry + 0x7a
def testPC := freshPC + 0x2c
def againPC := testPC + 8
def choosePC := entry + 0x13a
def savePC := choosePC + 14
def callPC := choosePC + 36
def returnPC := callPC + 10
def exhaustedPC := entry + 0x28e
def emptyPC := exhaustedPC + 8
def donePC := entry + 0x182

def window : Binary.Snapshot :=
  [⟨entry.toNat,58,0x9593c1b1039d75638df100c03633ffeb8613018907337cc27d2203810d935b015ac102000a1307010993edb2e9aae5cae90210300381091308a8⟩,
   ⟨freshPC.toNat,82,0x4b89bfe986e6ff1ce0e386c60107388387ea01a5636387aa6f081f68006308a6ec6308f8ea6318410741a019418a8833e52ae136fcbef8c686e6011ce36386c60007388387ea01a5636387aa6708114c0463⟩,
   ⟨choosePC.toNat,48,0x4503fb6080e7fffea09711888d368caae5ee01070d9341000c33e52ae136fcbef8c6862a85b64b89a021863e85c64b85⟩,
   ⟨exhaustedPC.toNat,10,0x650de52ae136fcbef8c6⟩]

def seed := rv_sites% window [entry,headerPC]
def header := rv_sites% window [headerPC,headerPC+24]

def check := rv_sites% window [freshPC,freshPC+4]
def readEnd := rv_sites% window [freshPC+4,freshPC+12]
def clampEnd := rv_sites% window [freshPC+12,freshPC+14]
def readStart := rv_sites% window [freshPC+14,freshPC+24]
def clampStart := rv_sites% window [freshPC+24,freshPC+26]
def spill := rv_sites% window [freshPC+26,freshPC+40]
def bump := rv_sites% window [freshPC+40,testPC]

def leftTest := rv_sites% window [testPC,testPC+4]
def rightTest := rv_sites% window [testPC+4,againPC]
def endTest := rv_sites% window [againPC,againPC+4]
def nextEnd := rv_sites% window [againPC+4,againPC+12]
def minEnd := rv_sites% window [againPC+12,againPC+14]
def nextStart := rv_sites% window [againPC+14,againPC+24]
def maxStart := rv_sites% window [againPC+24,againPC+28]

def chooseLeft := rv_sites% window [choosePC,choosePC+8]
def chooseRight := rv_sites% window [choosePC+8,savePC]
def save := rv_sites% window [savePC,callPC]
def call := rv_sites% window [callPC,returnPC]
def empty := rv_sites% window [exhaustedPC,emptyPC]

def firstPool := check ++ readEnd ++ clampEnd ++ readStart ++ clampStart ++ spill
def nextPool := nextEnd ++ minEnd ++ nextStart ++ maxStart ++ bump
def tests := leftTest ++ rightTest
def select := chooseLeft ++ chooseRight
def finish := save ++ call
def search := tests ++ endTest ++ nextPool ++ select ++ finish ++ empty
def sites := seed ++ header ++ firstPool ++ search
def rows := Early.code sites

theorem size : rows.length = 72 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Scan
