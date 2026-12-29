import M0.Runtime.Early.Samples
import M0.Runtime.Init.KernelInit.Stack
import M0.Runtime.Init.KernelInit.CpusData
import MachCSL.URunRW

/-! Fdt::cpus after the CPU extension prologue. The only register
assumption here is SP. All non-stack memory is returned unchanged. -/
namespace M0.KernelInit
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open Regions

def work (xs : Bytes) (rest : Memory) : Memory := ⟨floor, 0x30d0, xs⟩ :: rest

def observeFrame (check : RegMap → Bytes → Bool) (s : State) : Option Memory :=
  match s.mem with
  | x :: rest =>
    if checkWord x.base floor && x.len == 0x30d0 && check s.regs x.bytes
    then some rest else none
  | [] => none

section
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def stopped (cpu : CPU) (rest : Memory) (check : RegMap → Bytes → Bool) : IProp GF := iprop%
  ∃ (r : RegMap) (xs : Bytes), ⌜check r xs = true⌝ ∗ State.own cpu ⟨r, work xs rest⟩

theorem frameSound (cpu : CPU) (rest : Memory) (check : RegMap → Bytes → Bool)
    (s : State) (h : observeFrame check s = some rest) :
    s.own (GF := GF) cpu ⊢ stopped cpu rest check := by
  obtain ⟨r, m⟩ := s
  match m with
  | [] => contradiction
  | ⟨a,n,xs⟩ :: tail =>
    simp only [observeFrame] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq] at hp
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := hp
    obtain rfl := Option.some.inj h
    unfold stopped work
    iintro H
    iexists r, xs
    iframe H
    ipureintro
    exact hc

end

namespace Cpus

def table := Collect.table ++ Sites.all
def program := replay table indices
def extraRows := code Sites.all.flatten
def donePC := rv_pc% KA.extensionInit [30]

private def samples : Samples := ⟨roTable,roNames,dtStruct,dtStrings⟩
def projectRO := samples.projectRO
def projectDT := samples.projectDT
def inputOK := samples.matchesBytes

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt :=
  samples.project_eq ro dt h

def node : List Addr :=
  [(Rust.dtbVA + 0x238), 4, KA.deviceTree, (Rust.dtbVA + 0x240), 0xd04, (Rust.dtbVA + 0x40), 0xf04]

def values := node ++ [(Rust.dtbVA + 0x270),0xcd4] ++ node

def present (xs : Bytes) (off : Nat) : List Addr → Bool
  | [] => true
  | v :: vs => checkWord (read xs off 8) v && present xs (off+8) vs

def project (xs : Bytes) (off : Nat) : List Addr → Bytes
  | [] => xs
  | v :: vs => project (write xs off 8 v) (off+8) vs

theorem project_eq_of_present (xs : Bytes) (off : Nat) (vs : List Addr)
    (h : present xs off vs = true) : project xs off vs = xs := by
  induction vs generalizing xs off with
  | nil => rfl
  | cons v vs ih =>
    rw [present, Bool.and_eq_true, checkWord_eq] at h
    rw [project, Dram.unchanged _ h.1, ih _ _ h.2]

def savedPC := linked.extCall + 8

def linkedSP (xs : Bytes) := write xs 0x30c8 8 savedPC

theorem savedPC_eq (r : RegMap) (vs up : Bytes) (w : Nat → Addr) :
    checkWord (read (savedStack r vs up w) 0x30c8 8) savedPC = true := by
  kernel_rfl

def check (r : RegMap) (xs : Bytes) :=
  checkWord (r.get 2) frameSP && checkWord (read xs 0x30c8 8) savedPC &&
    present xs 0x2e80 values && xs 0x2f00 == 0

def start (r : RegMap) (xs ro dt : Bytes) : State :=
  ⟨r.set 2 frameSP, work (linkedSP xs) (sharedMem (projectRO ro) (projectDT dt))⟩

set_option maxRecDepth 65536 in
theorem counts : program.length = 11879 ∧ extraRows.length = 118 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem certificate (r : RegMap) (xs ro dt : Bytes) :
    observe prologueEnd (start r xs ro dt) program donePC (observeFrame check) =
      some (sharedMem (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end Cpus
end M0.KernelInit
