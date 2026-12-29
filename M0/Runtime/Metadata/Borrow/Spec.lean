import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Code
import M0.Runtime.Allocation.Stack
import MachCSL.Binary.Function

/-! Parameters of the call from frame metadata initialization to
`boot_pt::with_borrow`. The frame can occupy any owned stack locations
whose individual doubleword accesses are legal and mutually disjoint. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Bare M0.Early Allocation

abbrev Stores := List (PAddr × PAddr)
abbrev Saves := List (Reg × BitVec 12)

def fields : Saves := [(9,24),(11,32)]
def captures : Saves := [(10,88),(11,96),(12,104)]
def callee : Saves := [(1,216),(8,208),(9,200),(18,192),(19,184),(20,176),(21,168),
    (22,160),(23,152),(24,144),(25,136),(26,128),(27,120)]

def assignments (r : RegMap) (xs : Saves) : Stores :=
  xs.map fun x => (r.get 2 + x.2.signExtend 64, r.get x.1)

def addresses (r : RegMap) :=
  ((r.set 10 (r.get 2+24)).set 11 (r.get 2+32)).set 12 (r.get 2+16)

def called (r : RegMap) :=
  (((addresses r).set 10 (r.get 2+88)).set 1 (PcRel.upper (rv_next% Descriptor.exitPC [9]) entry)).set 1 returnPC

def pushed (r : RegMap) := (called r).set 2 (r.get 2 + (-224))

def finalRegs (r : RegMap) :=
  (((pushed r).set 8 (r.get 2+88)).set 1 (PcRel.upper (rv_next% entry [15]) guardPC)).set 1 guardReturn

def writes (r : RegMap) : Stores :=
  assignments r fields ++ (assignments (addresses r) captures ++ assignments (pushed r) callee)

abbrev disjoint (a b : PAddr) := apart (physical b) 8 (physical a) 8

structure Ready (s : State) : Prop where
  slots : ∀ v ∈ (writes s.regs).map Prod.fst,
    legal v 8 imageBank = true ∧ Has s.mem (physical v) 8
  distinct : ((writes s.regs).map Prod.fst).Pairwise disjoint

structure Post (s t : State) : Prop where
  regs : t.regs = finalRegs s.regs
  saved : ∀ item ∈ writes s.regs, Report.Word t.mem (physical item.1) 8 item.2
  shape : Shape s.mem t.mem
  keep : ∀ {a k v}, Report.Word s.mem a k v →
    (∀ item ∈ writes s.regs, apart (physical item.1) 8 a k) → Report.Word t.mem a k v

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := Descriptor.exitPC
  exitPC := guardPC
  code := Early.code sites
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow
