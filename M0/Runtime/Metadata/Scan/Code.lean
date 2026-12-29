import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Snapshot.Code
import M0.Runtime.Metadata.Claim.Code

/-! Subtract the descriptor allocation from each consumed interval.
All branch alternatives are drawn from four contiguous ELF windows. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early M0.Bare

def entry := Snapshot.exitPC
def headerPC := rv_next% entry [12]
def freshPC := rv_next% entry [44]
def testPC := rv_next% freshPC [17]
def againPC := rv_next% testPC [2]
def choosePC := rv_next% entry [116]
def savePC := rv_next% choosePC [7]
def callPC := rv_next% choosePC [16]
def returnPC := rv_next% callPC [3]
def exhaustedPC := rv_next% entry [234]
def emptyPC := rv_next% exhaustedPC [4]
def donePC := rv_next% entry [146]

def seed := rv_sites% KA.metadataSnapshot [entry,headerPC]
def header := rv_sites% KA.metadataSnapshot [headerPC,rv_next% headerPC [8]]

def check := rv_sites% KA.metadataSnapshot [freshPC,rv_next% freshPC [1]]
def readEnd := rv_sites% KA.metadataSnapshot [rv_next% freshPC [1],rv_next% freshPC [4]]
def clampEnd := rv_sites% KA.metadataSnapshot [rv_next% freshPC [4],rv_next% freshPC [5]]
def readStart := rv_sites% KA.metadataSnapshot [rv_next% freshPC [5],rv_next% freshPC [8]]
def clampStart := rv_sites% KA.metadataSnapshot [rv_next% freshPC [8],rv_next% freshPC [9]]
def spill := rv_sites% KA.metadataSnapshot [rv_next% freshPC [9],rv_next% freshPC [15]]
def bump := rv_sites% KA.metadataSnapshot [rv_next% freshPC [15],testPC]

def leftTest := rv_sites% KA.metadataSnapshot [testPC,rv_next% testPC [1]]
def rightTest := rv_sites% KA.metadataSnapshot [rv_next% testPC [1],againPC]
def endTest := rv_sites% KA.metadataSnapshot [againPC,rv_next% againPC [1]]
def nextEnd := rv_sites% KA.metadataSnapshot [rv_next% againPC [1],rv_next% againPC [4]]
def minEnd := rv_sites% KA.metadataSnapshot [rv_next% againPC [4],rv_next% againPC [5]]
def nextStart := rv_sites% KA.metadataSnapshot [rv_next% againPC [5],rv_next% againPC [8]]
def maxStart := rv_sites% KA.metadataSnapshot [rv_next% againPC [8],rv_next% againPC [10]]

def chooseLeft := rv_sites% KA.metadataSnapshot [choosePC,rv_next% choosePC [4]]
def chooseRight := rv_sites% KA.metadataSnapshot [rv_next% choosePC [4],savePC]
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
