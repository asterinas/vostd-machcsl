import M0.Code.PoolGlobalImage
import M0.Code.PoolSplitImage
import M0.Runtime.FrameAllocator.Resolve.Code
import M0.Runtime.Metadata.Claim.Loop

/-! Only empty orders are visited on the path down from the first
nonempty order. Each may already have an ID. Both variants rejoin
before setting the head, tail and list length. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early M0.Bare Metadata

def entry := rv_pc% KA.globalAllocChunk [53]
def tailPC := rv_pc% KA.globalAllocChunk [66]
def loadCountPC := rv_pc% KA.globalAllocChunk [67]
def leftPC := rv_pc% KA.globalAllocChunk [69]
def rightPC := rv_pc% KA.globalAllocChunk [70]
def saveCountPC := rv_pc% KA.globalAllocChunk [71]
def loopPC := rv_pc% KA.globalAllocChunk [75]
def predPC := rv_pc% KA.globalAllocChunk [76]
def shiftPC := rv_pc% KA.globalAllocChunk [77]
def xorPC := rv_pc% KA.globalAllocChunk [78]
def storePC := rv_pc% KA.globalAllocChunk [79]
def callPC := rv_pc% KA.globalAllocChunk [80]
def resumePC := rv_pc% KA.globalAllocChunk [83]
def claimPC := rv_pc% KA.globalAllocChunk [87]
def firstPC := rv_pc% KA.globalAllocChunk [91]
def secondPC := rv_pc% KA.globalAllocChunk [92]
def rankPC := rv_pc% KA.globalAllocChunk [93]
def tablePC := rv_pc% KA.globalAllocChunk [94]
def publishPC := rv_pc% KA.globalAllocChunk [95]
def labelPC := rv_pc% KA.globalAllocChunk [96]
def reusePC := rv_pc% KA.globalAllocChunk [99]
def reuseNextPC := rv_pc% KA.globalAllocChunk [100]
def headPC := rv_pc% KA.globalAllocChunk [104]
def freshPC := rv_pc% KA.globalAllocChunk [110]
def amoPC := rv_pc% KA.globalAllocChunk [111]
def checkPC := rv_pc% KA.globalAllocChunk [112]
def tagPC := rv_pc% KA.globalAllocChunk [114]
def tagNextPC := rv_pc% KA.globalAllocChunk [115]
def nonemptyPC := rv_pc% KA.globalAllocChunk [119]
def exitPC := rv_pc% KA.globalAllocChunk [128]

def setup := rv_sites% KA.poolSplitSnapshot [entry,tailPC]
def tail := rv_sites% KA.poolSplitSnapshot [tailPC,loadCountPC]
def loadCount := rv_sites% KA.poolSplitSnapshot [loadCountPC,leftPC]
def saveCount := rv_sites% KA.poolSplitSnapshot [saveCountPC,loopPC]
def pred := rv_sites% KA.poolSplitSnapshot [predPC,shiftPC]
def flip := rv_sites% KA.poolSplitSnapshot [xorPC,storePC]
def call := rv_sites% KA.poolSplitSnapshot [callPC,resumePC]
def resume := rv_sites% KA.poolSplitSnapshot [resumePC,claimPC]
def label := rv_sites% KA.poolSplitSnapshot [labelPC,reusePC]
def reuseNext := rv_sites% KA.poolSplitSnapshot [reuseNextPC,headPC]
def head := rv_sites% KA.poolSplitSnapshot [headPC,freshPC]
def fresh := rv_sites% KA.poolSplitSnapshot [freshPC,amoPC]
def check := rv_sites% KA.poolSplitSnapshot [checkPC,tagPC]
def tagNext := rv_sites% KA.poolSplitSnapshot [tagNextPC,nonemptyPC]

def leftRow := rv_row% KA.poolSplitSnapshot [leftPC]
def rightRow := rv_row% KA.poolSplitSnapshot [rightPC]
def orderRow := rv_row% KA.poolSplitSnapshot [loopPC]
def shiftRow := rv_row% KA.poolSplitSnapshot [shiftPC]
def storeRow := rv_row% KA.poolSplitSnapshot [storePC]
def firstRow := rv_row% KA.poolSplitSnapshot [firstPC]
def secondRow := rv_row% KA.poolSplitSnapshot [secondPC]
def rankRow := rv_row% KA.poolSplitSnapshot [rankPC]
def tableRow := rv_row% KA.poolSplitSnapshot [tablePC]
def publishRow := rv_row% KA.poolSplitSnapshot [publishPC]
def reuseRow := rv_row% KA.poolSplitSnapshot [reusePC]
def amoRow := rv_row% KA.poolSplitSnapshot [amoPC]
def tagRow := rv_row% KA.poolSplitSnapshot [tagPC]

def claim : Claim.Loop where
  pc := claimPC
  lr := rv_row% KA.poolSplitSnapshot [claimPC]
  check := rv_row% KA.poolSplitSnapshot [rv_pc% KA.globalAllocChunk [88]]
  sc := rv_row% KA.poolSplitSnapshot [rv_pc% KA.globalAllocChunk [89]]
  back := rv_row% KA.poolSplitSnapshot [rv_pc% KA.globalAllocChunk [90]]
  src := 12
  old := 11
  expected := 21
  result := 13
  off := 0x128

def beforeLookup : Switch.Code := [(loopPC,orderRow)] ++ code pred ++ [(shiftPC,shiftRow)] ++ code flip ++
  [(storePC,storeRow)] ++ code call

def lookupRows := beforeLookup ++ code (FrameAllocator.Resolve.sites false false) ++ code resume

def claimRows := claim.rows ++ [(firstPC,firstRow),(secondPC,secondRow),(rankPC,rankRow),
  (tablePC,tableRow),(publishPC,publishRow)]

def reuseRows := [(reusePC,reuseRow)] ++ code reuseNext
def freshRows := code fresh ++ [(amoPC,amoRow)] ++ code check ++ [(tagPC,tagRow)] ++ code tagNext
def idRows := code label ++ (reuseRows ++ freshRows)

def linkRows := code head ++ code tail ++ code loadCount ++ [(leftPC,leftRow),(rightPC,rightRow)] ++
  code saveCount

def roundRows := lookupRows ++ claimRows ++ idRows ++ linkRows
def rows := code setup ++ roundRows

theorem size : rows.length = 81 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Split
