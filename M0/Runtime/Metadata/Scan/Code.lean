import M0.Code.MetadataImage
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

def seed := rv_sites% KA.metadataSnapshot [entry,headerPC]
def header := rv_sites% KA.metadataSnapshot [headerPC,headerPC+24]

def check := rv_sites% KA.metadataSnapshot [freshPC,freshPC+4]
def readEnd := rv_sites% KA.metadataSnapshot [freshPC+4,freshPC+12]
def clampEnd := rv_sites% KA.metadataSnapshot [freshPC+12,freshPC+14]
def readStart := rv_sites% KA.metadataSnapshot [freshPC+14,freshPC+24]
def clampStart := rv_sites% KA.metadataSnapshot [freshPC+24,freshPC+26]
def spill := rv_sites% KA.metadataSnapshot [freshPC+26,freshPC+40]
def bump := rv_sites% KA.metadataSnapshot [freshPC+40,testPC]

def leftTest := rv_sites% KA.metadataSnapshot [testPC,testPC+4]
def rightTest := rv_sites% KA.metadataSnapshot [testPC+4,againPC]
def endTest := rv_sites% KA.metadataSnapshot [againPC,againPC+4]
def nextEnd := rv_sites% KA.metadataSnapshot [againPC+4,againPC+12]
def minEnd := rv_sites% KA.metadataSnapshot [againPC+12,againPC+14]
def nextStart := rv_sites% KA.metadataSnapshot [againPC+14,againPC+24]
def maxStart := rv_sites% KA.metadataSnapshot [againPC+24,againPC+28]

def chooseLeft := rv_sites% KA.metadataSnapshot [choosePC,choosePC+8]
def chooseRight := rv_sites% KA.metadataSnapshot [choosePC+8,savePC]
def save := rv_sites% KA.metadataSnapshot [savePC,callPC]
def call := rv_sites% KA.metadataSnapshot [callPC,returnPC]
def empty := rv_sites% KA.metadataSnapshot [exhaustedPC,emptyPC]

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
