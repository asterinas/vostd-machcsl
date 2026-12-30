import M0.Code.PoolImage
import M0.Code.PoolLocalTakeImage
import M0.Runtime.FrameAllocator.Resolve.Code
import M0.Runtime.Metadata.Claim.Loop

/-! Only empty orders are visited on the path down from the first
nonempty order. Each may already have an ID. Both variants rejoin
before setting the head, tail and list length. -/
namespace M0.Runtime.Kspace.Pool.Divide.Hart
open MachCSL M0.Early M0.Bare Metadata

def entry := rv_pc% KA.localAllocChunk [53]
def tailPC := rv_pc% KA.localAllocChunk [66]
def loadCountPC := rv_pc% KA.localAllocChunk [67]
def leftPC := rv_pc% KA.localAllocChunk [69]
def rightPC := rv_pc% KA.localAllocChunk [70]
def saveCountPC := rv_pc% KA.localAllocChunk [71]
def loopPC := rv_pc% KA.localAllocChunk [75]
def predPC := rv_pc% KA.localAllocChunk [76]
def shiftPC := rv_pc% KA.localAllocChunk [77]
def xorPC := rv_pc% KA.localAllocChunk [78]
def storePC := rv_pc% KA.localAllocChunk [79]
def callPC := rv_pc% KA.localAllocChunk [80]
def resumePC := rv_pc% KA.localAllocChunk [83]
def claimPC := rv_pc% KA.localAllocChunk [87]
def firstPC := rv_pc% KA.localAllocChunk [91]
def secondPC := rv_pc% KA.localAllocChunk [92]
def rankPC := rv_pc% KA.localAllocChunk [93]
def tablePC := rv_pc% KA.localAllocChunk [94]
def publishPC := rv_pc% KA.localAllocChunk [95]
def labelPC := rv_pc% KA.localAllocChunk [96]
def reusePC := rv_pc% KA.localAllocChunk [99]
def reuseNextPC := rv_pc% KA.localAllocChunk [100]
def headPC := rv_pc% KA.localAllocChunk [104]
def freshPC := rv_pc% KA.localAllocChunk [110]
def amoPC := rv_pc% KA.localAllocChunk [111]
def checkPC := rv_pc% KA.localAllocChunk [112]
def tagPC := rv_pc% KA.localAllocChunk [114]
def tagNextPC := rv_pc% KA.localAllocChunk [115]
def nonemptyPC := rv_pc% KA.localAllocChunk [119]
def exitPC := rv_pc% KA.localAllocChunk [128]

def setup := rv_sites% KA.poolLocalTakeSnapshot [entry,tailPC]
def tail := rv_sites% KA.poolLocalTakeSnapshot [tailPC,loadCountPC]
def loadCount := rv_sites% KA.poolLocalTakeSnapshot [loadCountPC,leftPC]
def saveCount := rv_sites% KA.poolLocalTakeSnapshot [saveCountPC,loopPC]
def pred := rv_sites% KA.poolLocalTakeSnapshot [predPC,shiftPC]
def flip := rv_sites% KA.poolLocalTakeSnapshot [xorPC,storePC]
def call := rv_sites% KA.poolLocalTakeSnapshot [callPC,resumePC]
def resume := rv_sites% KA.poolLocalTakeSnapshot [resumePC,claimPC]
def label := rv_sites% KA.poolLocalTakeSnapshot [labelPC,reusePC]
def reuseNext := rv_sites% KA.poolLocalTakeSnapshot [reuseNextPC,headPC]
def head := rv_sites% KA.poolLocalTakeSnapshot [headPC,freshPC]
def fresh := rv_sites% KA.poolLocalTakeSnapshot [freshPC,amoPC]
def check := rv_sites% KA.poolLocalTakeSnapshot [checkPC,tagPC]
def tagNext := rv_sites% KA.poolLocalTakeSnapshot [tagNextPC,nonemptyPC]

def leftRow := rv_row% KA.poolLocalTakeSnapshot [leftPC]
def rightRow := rv_row% KA.poolLocalTakeSnapshot [rightPC]
def orderRow := rv_row% KA.poolLocalTakeSnapshot [loopPC]
def shiftRow := rv_row% KA.poolLocalTakeSnapshot [shiftPC]
def storeRow := rv_row% KA.poolLocalTakeSnapshot [storePC]
def firstRow := rv_row% KA.poolLocalTakeSnapshot [firstPC]
def secondRow := rv_row% KA.poolLocalTakeSnapshot [secondPC]
def rankRow := rv_row% KA.poolLocalTakeSnapshot [rankPC]
def tableRow := rv_row% KA.poolLocalTakeSnapshot [tablePC]
def publishRow := rv_row% KA.poolLocalTakeSnapshot [publishPC]
def reuseRow := rv_row% KA.poolLocalTakeSnapshot [reusePC]
def amoRow := rv_row% KA.poolLocalTakeSnapshot [amoPC]
def tagRow := rv_row% KA.poolLocalTakeSnapshot [tagPC]

def claim : Claim.Loop where
  pc := claimPC
  lr := rv_row% KA.poolLocalTakeSnapshot [claimPC]
  check := rv_row% KA.poolLocalTakeSnapshot [rv_pc% KA.localAllocChunk [88]]
  sc := rv_row% KA.poolLocalTakeSnapshot [rv_pc% KA.localAllocChunk [89]]
  back := rv_row% KA.poolLocalTakeSnapshot [rv_pc% KA.localAllocChunk [90]]
  src := 12
  old := 11
  expected := 21
  result := 13
  off := 0x126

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

end M0.Runtime.Kspace.Pool.Divide.Hart
