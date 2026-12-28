import M0.Memory.Regions.DramInput

/-! One physical RAM region, with its byte tag and the record count.
No constraint is imposed on record padding or unused array elements. -/
namespace M0.Regions.Dram
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def recorded (r : RegMap) (lo dst gap : Bytes) : Prop :=
  r.get 2 = frameSP ∧
  r.get 8 = 512 ∧
  r.get 9 = (KA.sp - 0x3148) ∧
  r.get 16 = 0 ∧
  r.get 18 = KA.deviceTree ∧
  r.get 19 = destination ∧
  r.get 20 = (destination + 0x3000) ∧
  r.get 21 = (KA.deviceTree - 0x20) ∧
  r.get 22 = (frameSP + 0x3020) ∧
  r.get 23 = 1 ∧
  r.get 24 = 3 ∧
  r.get 25 = 2 ∧
  r.get 26 = 1 ∧
  r.get 27 = 512 ∧
  read lo 0x6d10 8 = dtb ∧
  read gap 0 8 = 1 ∧
  read dst 0 8 = M0.bootConfig.base ∧
  read dst 8 8 = M0.bootConfig.bytes ∧
  dst 16 = 8

def check (r : RegMap) (lo dst gap : Bytes) : Bool :=
  checkWord (r.get 2) frameSP &&
  checkWord (r.get 8) 512 &&
  checkWord (r.get 9) (KA.sp - 0x3148) &&
  checkWord (r.get 16) 0 &&
  checkWord (r.get 18) KA.deviceTree &&
  checkWord (r.get 19) destination &&
  checkWord (r.get 20) (destination + 0x3000) &&
  checkWord (r.get 21) (KA.deviceTree - 0x20) &&
  checkWord (r.get 22) (frameSP + 0x3020) &&
  checkWord (r.get 23) 1 &&
  checkWord (r.get 24) 3 &&
  checkWord (r.get 25) 2 &&
  checkWord (r.get 26) 1 &&
  checkWord (r.get 27) 512 &&
  checkWord (read lo 0x6d10 8) dtb &&
  checkWord (read gap 0 8) 1 &&
  checkWord (read dst 0 8) M0.bootConfig.base &&
  checkWord (read dst 8 8) M0.bootConfig.bytes &&
  dst 16 == 8

theorem check_iff (r : RegMap) (lo dst gap : Bytes) :
    check r lo dst gap = true ↔ recorded r lo dst gap := by
  simp only [check, recorded, Bool.and_eq_true, checkWord_eq, beq_iff_eq, and_assoc]

def observeDram (s : State) : Option Memory :=
  match s.mem with
  | a :: b :: c :: d :: tail =>
    if checkWord a.base deep && a.len == 0x6d18 &&
        checkWord b.base (phys destination) && b.len == 0x3000 &&
        checkWord c.base Search.gapPA && c.len == 0xf0 &&
        checkWord d.base (phys source) && d.len == 0x3000 && check s.regs a.bytes b.bytes c.bytes
    then some tail else none
  | _ => none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo dst gap src : Bytes), ⌜recorded r lo dst gap ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, mem lo dst gap src ro dt⟩

theorem sound (cpu : CPU) (ro dt : Bytes) (s : State) (hg : bootGP s.regs)
    (h : observeDram s = some (sharedMem ro dt)) :
    s.own (GF := GF) cpu ⊢ result cpu ro dt := by
  obtain ⟨r, spans⟩ := s
  match spans with
  | ⟨a, n, lo⟩ :: ⟨b, m, dst⟩ :: ⟨c, k, gap⟩ :: ⟨d, l, src⟩ :: tail =>
    simp only [observeDram] at h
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

end M0.Regions.Dram
