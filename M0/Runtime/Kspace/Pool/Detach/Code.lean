import M0.Runtime.Kspace.Pool.Detach.Hart
import M0.Runtime.Kspace.Pool.Remove.Code
import M0.Runtime.Kspace.Pool.Detach.Spec

/-! Both monomorphizations have the same instructions up to their
program counters. All code-site choices are independent of the
bucket array, descriptor data and selected order. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Bare M0.Early Iris

inductive Target | shared | hart

namespace Target

def pick {α : Type} (t : Target) (shared hart : α) : α :=
  match t with
  | .shared => shared
  | .hart => hart

variable (t : Target)

def entry := t.pick Remove.entry Hart.entry
def prevPC := t.pick Remove.prevPC Hart.prevPC
def nextPC := t.pick Remove.nextPC Hart.nextPC
def replacePC := t.pick Remove.replacePC Hart.replacePC
def onePC := t.pick Remove.onePC Hart.onePC
def morePC := t.pick Remove.morePC Hart.morePC
def shiftPC := t.pick Remove.shiftPC Hart.shiftPC
def backPC := t.pick Remove.backPC Hart.backPC
def firstPC := t.pick Remove.firstPC Hart.firstPC
def secondPC := t.pick Remove.secondPC Hart.secondPC
def countPC := t.pick Remove.countPC Hart.countPC
def tagPC := t.pick Remove.tagPC Hart.tagPC
def testPC := t.pick Remove.testPC Hart.testPC
def splitPC := t.pick Remove.splitPC Hart.splitPC
def exactPC := t.pick Remove.exactPC Hart.exactPC
def header := t.pick Remove.header Hart.header
def prevRow := t.pick Remove.prevRow Hart.prevRow
def nextRow := t.pick Remove.nextRow Hart.nextRow
def replaceHead := t.pick Remove.replaceHead Hart.replaceHead
def more := t.pick Remove.more Hart.more
def shift := t.pick Remove.shift Hart.shift
def backRow := t.pick Remove.backRow Hart.backRow
def firstRow := t.pick Remove.firstRow Hart.firstRow
def secondRow := t.pick Remove.secondRow Hart.secondRow
def count := t.pick Remove.count Hart.count
def tagRow := t.pick Remove.tagRow Hart.tagRow
def test := t.pick Remove.test Hart.test

def exitPC (req k : Nat) := if req = k then t.exactPC else t.splitPC
def backEntry : List PAddr → PAddr
  | [] => t.shiftPC
  | _::_ => t.morePC

def tailStore := t.pick
  (rv_sites% KA.poolRemoveSnapshot [Remove.backPC,Remove.firstPC])
  (rv_sites% KA.poolLocalTakeSnapshot [Hart.backPC,Hart.firstPC])

def headRows := code t.header ++ [(t.prevPC,t.prevRow),(t.nextPC,t.nextRow)] ++ code t.replaceHead
def backRows := code (t.more ++ t.shift) ++ [(t.backPC,t.backRow)]
def linkRows : Switch.Code := [(t.firstPC,t.firstRow),(t.secondPC,t.secondRow)]
def endRows := code t.count ++ [(t.tagPC,t.tagRow)] ++ code t.test
def rows := t.headRows ++ t.backRows ++ t.linkRows ++ t.endRows

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (req k : Nat) (a : PAddr)
    (xs : List PAddr) (id base : PAddr) : Binary.Contract GF where
  entry := t.entry
  exitPC := t.exitPC req k
  code := t.rows
  pre := s.own cpu
  post := iprop% ∃ u : State, ⌜Post b s u req k a xs id base⌝ ∗ u.own cpu

end Target
end M0.Runtime.Kspace.Pool.Detach
