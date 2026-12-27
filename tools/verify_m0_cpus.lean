import M0.Runtime.Reloc.Family
import M0.Runtime.Reloc.Proposals
import MachCSL.Binary.Embed

/-! A two-slot template with all nonempty enabled subsets. Only the ISA
loop needs additional symbolic runs for the two failed-CPU cases.
The CPU search, child calls, reservation and chosen traces are shared. -/

namespace M0.CpuChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)
def src : File := binary_file% ".lake/m0/virt-2-64.dtb"

elab "two_slots%" : term => proposeRoute image src
def route : Child.Route := two_slots%

def firstOff := (Family.withStatus src 0 false).get (by decide +kernel)
def secondOff := (Family.withStatus src 1 false).get (by decide +kernel)

elab "first_off%" : term =>
  proposeCuts (Family.probeMask firstOff) (Feature.data image firstOff) Feature.start Feature.stop

def firstCuts : List (Nat × Cut) := first_off%

theorem firstChecked : Family.checked (Family.probeMask firstOff)
    (Feature.data image firstOff) Feature.Final Feature.start firstCuts := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def firstProbe : Family.Probe image firstOff :=
  ⟨(firstCuts.map Prod.fst).sum,firstCuts,rfl,firstChecked⟩

elab "second_off%" : term =>
  proposeCuts (Family.probeMask secondOff) (Feature.data image secondOff) Feature.start Feature.stop

def secondCuts : List (Nat × Cut) := second_off%

theorem secondChecked : Family.checked (Family.probeMask secondOff)
    (Feature.data image secondOff) Feature.Final Feature.start secondCuts := by
  repeat' refine Family.push (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by decide +kernel⟩

def secondProbe : Family.Probe image secondOff :=
  ⟨(secondCuts.map Prod.fst).sum,secondCuts,rfl,secondChecked⟩

def variants : List (Family.Probe.Entry image) :=
  [⟨firstOff,firstProbe⟩,⟨secondOff,secondProbe⟩]

/-- Keep the slot names, change both reg cells, timebase and RAM together. -/
private def change (file : File) : Option File := do
  let a ← Family.withId file 0 3
  let b ← Family.withId a 1 13
  let t ← Family.withTimebase b 12000000
  return Family.withBank t ⟨0x80000000,8 * 2^30⟩

def both := (change src).get (by decide +kernel)
def only13 := (change firstOff).get (by decide +kernel)
def only3 := (change secondOff).get (by decide +kernel)

example : Runtime.discover both = some ⟨⟨0x80000000,8 * 2^30⟩,[3,13]⟩ := by kernel_rfl
example : Runtime.discover only13 = some ⟨⟨0x80000000,8 * 2^30⟩,[13]⟩ := by kernel_rfl
example : Runtime.discover only3 = some ⟨⟨0x80000000,8 * 2^30⟩,[3]⟩ := by kernel_rfl

-- A status change cannot silently reuse the original extension loop.
example : Family.agrees (Family.probeMask src) src only13 = false := by kernel_rfl
example : Family.agrees (Family.probeMask firstOff) firstOff only3 = false := by kernel_rfl
example : Family.agrees (Family.scanMask src) src (Family.Edit.put src 0 0) = false := by kernel_rfl

def board : MachineConfig := ⟨16,⟨0x80000000,8 * 2^30⟩⟩
local instance cpuBoard : Board := ⟨board,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance cpuWindow : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

def pa : PAddr := 0x27fe00000

example : deviceFits machine image only13 pa 0x200000 3 1 = false := by kernel_rfl
example : deviceFits machine image only3 pa 0x200000 13 1 = false := by kernel_rfl
example : deviceFits machine image both pa 0x200000 3 1 = false := by kernel_rfl
private def duplicate := (Family.withId both 0 13).get (by decide +kernel)
example : deviceFits machine image duplicate pa 0x200000 13 2 = false := by kernel_rfl

variable (c : Family.Certificate image src 2) (plan : c.route = route)
include plan

theorem sameStatus : c.reusable both 2 = true := by
  unfold Family.Certificate.reusable Family.Certificate.accepts
  rw [plan]
  kernel_rfl

theorem firstFailed : c.supported variants only13 1 = true := by
  unfold Family.Certificate.supported Family.Certificate.accepts
  rw [plan]
  kernel_rfl

theorem secondFailed : c.supported variants only3 1 = true := by
  unfold Family.Certificate.supported Family.Certificate.accepts
  rw [plan]
  kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (linked : Runtime.Linked image)
include linked

def Reached (file : File) (hid : Nat) :=
  ∃ (s : Selection machine file pa 0x200000 hid) (ap : Nat),
    let n := ap + Metadata.suffixBlocks s.input.config
    s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
      (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap

theorem sparseBoot : Reached (GF := GF) both 13 :=
  fromCertifiedDevice (c.reuse (sameStatus c plan)) linked (by kernel_rfl)

theorem firstFailedBoot : Reached (GF := GF) only13 13 :=
  fromCertifiedDevice (c.reuseAny variants (firstFailed c plan)) linked (by kernel_rfl)

theorem secondFailedBoot : Reached (GF := GF) only3 3 :=
  fromCertifiedDevice (c.reuseAny variants (secondFailed c plan)) linked (by kernel_rfl)

end M0.CpuChecks
