import M0.Code.Advance
import M0.Memory.Regions.Collect.Input

/-! The three records before normalization describe RAM, the loaded
kernel image and the DTB. The kernel range uses physical addresses. -/
namespace M0.Regions.Collect
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def output := KA.sp - 0x3148

def fields (dst : Bytes) : Prop :=
  read dst 0 8 = M0.bootConfig.base ∧ read dst 8 8 = M0.bootConfig.bytes ∧ dst 16 = 8 ∧
  read dst 24 8 = KA.linked.physBase ∧ read dst 32 8 = KA.bssEnd - KA.kernelBase ∧ dst 40 = 4 ∧
  read dst 48 8 = dtb ∧ read dst 56 8 = M0.bootConfig.blobBytes ∧ dst 64 = 5

def recorded (r : RegMap) (dst gap : Bytes) : Prop :=
  r.get 1 = (rv_next% entry [370]) ∧ r.get 2 = frameSP ∧ r.get 8 = 32 ∧ r.get 9 = output ∧
  r.get 10 = output ∧ r.get 11 = destination ∧ r.get 18 = KA.deviceTree ∧
  r.get 19 = destination ∧ r.get 20 = destination + 0x3000 ∧ r.get 21 = fdtAnchor ∧
  r.get 22 = frameSP + 0x3020 ∧ r.get 23 = 16 ∧ read gap 0 8 = 3 ∧ fields dst

def check (r : RegMap) (dst gap : Bytes) : Bool :=
  checkWord (r.get 1) (rv_next% entry [370]) && checkWord (r.get 2) frameSP &&
  checkWord (r.get 8) 32 && checkWord (r.get 9) output && checkWord (r.get 10) output &&
  checkWord (r.get 11) destination && checkWord (r.get 18) KA.deviceTree &&
  checkWord (r.get 19) destination && checkWord (r.get 20) (destination + 0x3000) &&
  checkWord (r.get 21) fdtAnchor && checkWord (r.get 22) (frameSP + 0x3020) &&
  checkWord (r.get 23) 16 && checkWord (read gap 0 8) 3 &&
  checkWord (read dst 0 8) M0.bootConfig.base && checkWord (read dst 8 8) M0.bootConfig.bytes && dst 16 == 8 &&
  checkWord (read dst 24 8) KA.linked.physBase &&
  checkWord (read dst 32 8) (KA.bssEnd - KA.kernelBase) && dst 40 == 4 &&
  checkWord (read dst 48 8) dtb && checkWord (read dst 56 8) M0.bootConfig.blobBytes && dst 64 == 5

theorem check_iff (r : RegMap) (dst gap : Bytes) :
    check r dst gap = true ↔ recorded r dst gap := by
  simp only [check, recorded, fields, Bool.and_eq_true, checkWord_eq, beq_iff_eq, and_assoc]

def observeRegions (s : State) : Option Memory :=
  match s.mem with
  | a :: b :: c :: d :: tail =>
    if checkWord a.base deep && a.len == 0x6d18 &&
        checkWord b.base (phys destination) && b.len == 0x3000 &&
        checkWord c.base Search.gapPA && c.len == 0xf0 &&
        checkWord d.base (phys source) && d.len == 0x3000 && check s.regs b.bytes c.bytes
    then some tail else none
  | _ => none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo dst gap src : Bytes), ⌜recorded r dst gap ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, mem lo dst gap src ro dt⟩

theorem sound (cpu : CPU) (ro dt : Bytes) (s : State) (hg : bootGP s.regs)
    (h : observeRegions s = some (shared ro dt)) :
    s.own (GF := GF) cpu ⊢ result cpu ro dt := by
  obtain ⟨r, spans⟩ := s
  match spans with
  | ⟨a, n, lo⟩ :: ⟨b, m, dst⟩ :: ⟨c, k, gap⟩ :: ⟨d, l, src⟩ :: tail =>
    simp only [observeRegions] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, check_iff] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hret⟩ := hp
    obtain rfl := Option.some.inj h
    unfold result
    iintro H
    iexists r, lo, dst, gap, src
    isplit
    · ipureintro; exact ⟨hret, hg⟩
    unfold mem
    iexact H
  | [] | [_] | [_, _] | [_, _, _] => contradiction

end M0.Regions.Collect
