import M0.Runtime.Metadata.Borrow.Walk.Code
import M0.Runtime.Metadata.Borrow.Stores

/-! Stack requirements for a nonterminal walker invocation. The
physical address and input level are arguments of the caller. These
instructions compute the page interval before dereferencing it. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL LeanRV64D M0.Early Allocation

def callee : Saves := [(1,88),(8,80),(9,72),(18,64),(19,56),(20,48),(21,40),(22,32),(23,24)]

def pushed (r : RegMap) := r.set 2 (r.get 2 + (-96))
def writes (r : RegMap) := assignments (pushed r) callee

def start (r : RegMap) := r.get 10 + 0xffff800000000000

/-- Cursor into a direct-mapped page of 512 PTEs.
Index 512 is the exclusive end used by the walker. -/
def cursorAt (page : PAddr) (i : Nat) : PAddr :=
  Allocation.direct page + BitVec.ofNat 64 (8 * i)

def child (r : RegMap) := (r.get 11 + (-1)) &&& 255

def result (r : RegMap) :=
  let t := ((((pushed r).set 8 (r.get 11)).set 11 2).set 11 (-1)).set 12 (r.get 11 + (-1))
  let u := ((t.set 13 0xffffffffe0000000).set 11 0xffff800000000000).set 13 0x7ffffffff000
  let v := ((u.set 19 (start r)).set 20 (r.get 10 - 0x7ffffffff000)).set 21 1
  ((v.set 10 0xfffffffffff00000).set 22 0x00fffffffffff000).set 9 (child r)

structure Ready (s : State) : Prop where
  descend : 2 ≤ s.regs.get 11
  slots : CanStore s.mem (writes s.regs)
  distinct : ((writes s.regs).map Prod.fst).Pairwise disjoint

structure Post (s t : State) : Prop where
  regs : t.regs = result s.regs
  beginPage : t.regs.get 19 = start s.regs
  endPage : t.regs.get 20 = start s.regs + 4096
  nextLevel : t.regs.get 9 = child s.regs
  saved : ∀ item ∈ writes s.regs, Report.Word t.mem (physical item.1) 8 item.2
  shape : Shape s.mem t.mem
  keep : ∀ {a k v}, Report.Word s.mem a k v →
    (∀ item ∈ writes s.regs, apart (physical item.1) 8 a k) → Report.Word t.mem a k v

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := Root.dfsPC
  exitPC := loadPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Walk
