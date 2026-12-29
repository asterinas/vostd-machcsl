import M0.Runtime.Metadata.Borrow.Unwind.Code
import M0.Runtime.Metadata.Borrow.Traversal.Store

/-! The store updates a PTE in the separate translation resources.
The walker still has the original register file and stack after that
store. Every fact here refers to the latter resources only. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open FrameMeta (metaSP)

def rootSP := metaSP + (-224)
def childSP := rootSP + (-96)
def localSP := childSP + (-96)

def last (t : State) := t.set 19 (t.regs.get 19 + 8)
def atExit (t : State) := Skip.advance (last t) 0

/-- The saved values can be tracked even while another frame is active. -/
def Slots (r : RegMap) (m : Memory) : Prop :=
  ∀ i ∈ Walk.callee, PadIntegral.Read imageBank m
    (r.get 2 + (-96) + i.2.signExtend 64) 8 (r.get i.1)

structure Ready (s t u : State) : Prop where
  parent : ∃ a, Walk.Post s a ∧ Dive.Post a u
  step : Early.run jumpPC t edgeSites imageBank = some (Walk.loadPC,last t)
  check : Skip.ReadyAt true imageBank (last t) 0
  addr : Skip.address (last t) = KA.bootL3 + 0xff8
  finish : Finish.Ready u.regs (atExit t)
  target : jumpPc (u.regs.get 1) = Dive.returnPC
  ptr : u.regs.get 2 = childSP
  space : Walk.StackSpace t.mem
  rootSlots : Slots s.regs t.mem

structure Post (s t q : State) : Prop where
  trace : ∃ u, Ready s t u ∧ Finish.Post u.regs (atExit t) q
  mem : q.mem = t.mem
  space : Walk.StackSpace q.mem
  stack : q.regs.get 2 = childSP
  ret : q.regs.get 1 = Dive.returnPC
  cursor : q.regs.get 19 = Walk.cursorAt KA.rootPageTable 511
  rootReady : Finish.Ready s.regs q
  child : q.regs.get 18 = KA.bootL3
  tag : q.regs.get 21 = 1
  flags : q.regs.get 23 = 0
  level : q.regs.get 8 = s.regs.get 11

end M0.Runtime.Metadata.Borrow.Unwind
