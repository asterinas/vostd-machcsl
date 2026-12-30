import M0.Runtime.Kspace.Pool.Detach.Code
import M0.Runtime.Kspace.Pool.Split.Code
import M0.Runtime.Kspace.Pool.Divide.Hart

/-! A common splitting loop for the two linked buddy allocators.
Each target retains its own checked PCs, control transfers and
LR/SC branch displacement. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early M0.Bare Metadata
open Detach (Target)

variable (src : Target)

def entry := src.pick Split.entry Hart.entry
def tailPC := src.pick Split.tailPC Hart.tailPC
def loadCountPC := src.pick Split.loadCountPC Hart.loadCountPC
def leftPC := src.pick Split.leftPC Hart.leftPC
def rightPC := src.pick Split.rightPC Hart.rightPC
def saveCountPC := src.pick Split.saveCountPC Hart.saveCountPC
def loopPC := src.pick Split.loopPC Hart.loopPC
def predPC := src.pick Split.predPC Hart.predPC
def shiftPC := src.pick Split.shiftPC Hart.shiftPC
def xorPC := src.pick Split.xorPC Hart.xorPC
def storePC := src.pick Split.storePC Hart.storePC
def callPC := src.pick Split.callPC Hart.callPC
def resumePC := src.pick Split.resumePC Hart.resumePC
def claimPC := src.pick Split.claimPC Hart.claimPC
def firstPC := src.pick Split.firstPC Hart.firstPC
def secondPC := src.pick Split.secondPC Hart.secondPC
def rankPC := src.pick Split.rankPC Hart.rankPC
def tablePC := src.pick Split.tablePC Hart.tablePC
def publishPC := src.pick Split.publishPC Hart.publishPC
def labelPC := src.pick Split.labelPC Hart.labelPC
def reusePC := src.pick Split.reusePC Hart.reusePC
def reuseNextPC := src.pick Split.reuseNextPC Hart.reuseNextPC
def headPC := src.pick Split.headPC Hart.headPC
def freshPC := src.pick Split.freshPC Hart.freshPC
def amoPC := src.pick Split.amoPC Hart.amoPC
def checkPC := src.pick Split.checkPC Hart.checkPC
def tagPC := src.pick Split.tagPC Hart.tagPC
def tagNextPC := src.pick Split.tagNextPC Hart.tagNextPC
def nonemptyPC := src.pick Split.nonemptyPC Hart.nonemptyPC
def exitPC := src.pick Split.exitPC Hart.exitPC
def setup := src.pick Split.setup Hart.setup
def tail := src.pick Split.tail Hart.tail
def loadCount := src.pick Split.loadCount Hart.loadCount
def saveCount := src.pick Split.saveCount Hart.saveCount
def pred := src.pick Split.pred Hart.pred
def flip := src.pick Split.flip Hart.flip
def call := src.pick Split.call Hart.call
def resume := src.pick Split.resume Hart.resume
def label := src.pick Split.label Hart.label
def reuseNext := src.pick Split.reuseNext Hart.reuseNext
def head := src.pick Split.head Hart.head
def fresh := src.pick Split.fresh Hart.fresh
def check := src.pick Split.check Hart.check
def tagNext := src.pick Split.tagNext Hart.tagNext
def leftRow := src.pick Split.leftRow Hart.leftRow
def rightRow := src.pick Split.rightRow Hart.rightRow
def orderRow := src.pick Split.orderRow Hart.orderRow
def shiftRow := src.pick Split.shiftRow Hart.shiftRow
def storeRow := src.pick Split.storeRow Hart.storeRow
def firstRow := src.pick Split.firstRow Hart.firstRow
def secondRow := src.pick Split.secondRow Hart.secondRow
def rankRow := src.pick Split.rankRow Hart.rankRow
def tableRow := src.pick Split.tableRow Hart.tableRow
def publishRow := src.pick Split.publishRow Hart.publishRow
def reuseRow := src.pick Split.reuseRow Hart.reuseRow
def amoRow := src.pick Split.amoRow Hart.amoRow
def tagRow := src.pick Split.tagRow Hart.tagRow
def claim := src.pick Split.claim Hart.claim

def tablePCRel := src.pick (rv_pc% KA.globalAllocChunk [57]) (rv_pc% KA.localAllocChunk [57])
def listPCRel := src.pick (rv_pc% KA.globalAllocChunk [61]) (rv_pc% KA.localAllocChunk [61])
def loadFail := src.pick (rv_pc% KA.globalAllocChunk [189]) (rv_pc% KA.localAllocChunk [189])
def countFail := src.pick (rv_pc% KA.globalAllocChunk [204]) (rv_pc% KA.localAllocChunk [204])
def prevFail := src.pick (rv_pc% KA.globalAllocChunk [122]) (rv_pc% KA.localAllocChunk [122])
def backFail := src.pick (rv_pc% KA.globalAllocChunk [124]) (rv_pc% KA.localAllocChunk [124])

def beforeLookup : Switch.Code := [((loopPC src),(orderRow src))] ++ code (pred src) ++ [((shiftPC src),(shiftRow src))] ++ code (flip src) ++
  [((storePC src),(storeRow src))] ++ code (call src)

def lookupRows := (beforeLookup src) ++ code (FrameAllocator.Resolve.sites false false) ++ code (resume src)

def claimRows := (claim src).rows ++ [((firstPC src),(firstRow src)),((secondPC src),(secondRow src)),((rankPC src),(rankRow src)),
  ((tablePC src),(tableRow src)),((publishPC src),(publishRow src))]

def reuseRows := [((reusePC src),(reuseRow src))] ++ code (reuseNext src)
def freshRows := code (fresh src) ++ [((amoPC src),(amoRow src))] ++ code (check src) ++ [((tagPC src),(tagRow src))] ++ code (tagNext src)
def idRows := code (label src) ++ ((reuseRows src) ++ (freshRows src))

def linkRows := code (head src) ++ code (tail src) ++ code (loadCount src) ++ [((leftPC src),(leftRow src)),((rightPC src),(rightRow src))] ++
  code (saveCount src)

def roundRows := (lookupRows src) ++ (claimRows src) ++ (idRows src) ++ (linkRows src)
def rows := code (setup src) ++ (roundRows src)


end M0.Runtime.Kspace.Pool.Divide
