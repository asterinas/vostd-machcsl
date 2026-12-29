import M0.Code.Advance
import M0.Memory.Regions.Normalize.Spec
import M0.Memory.Regions.Normalize.AlignSites
import MachCSL.URunRW

/-! Prove the three ranges are page aligned by the first pass, including
the page rounding of the supplied DTB length. -/
namespace M0.Regions.Normalize.Align
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def regs : List (Reg × Addr) :=
  [(1, (rv_next% entry [370])), (2, frameSP), (8, 32), (9, Collect.output), (10, Collect.output),
   (11, destination), (18, KA.deviceTree), (19, destination), (20, destination + 0x3000),
   (21, fdtAnchor), (22, frameSP + 0x3020), (23, 16)]

def work (save dst gap : Bytes) : Memory :=
  [⟨phys bound, 0x60, save⟩, ⟨phys destination, 0x3000, dst⟩, ⟨Search.gapPA, 0xf0, gap⟩]

def start (r : RegMap) (save dst gap : Bytes) : State :=
  ⟨Reserved.update r regs, work save (seed dst kernelBytes M0.bootConfig.blobBytes) (write gap 0 8 3)⟩

theorem start_eq (r : RegMap) (save dst gap : Bytes) (h : Collect.recorded r dst gap) :
    start r save dst gap = ⟨r, work save dst gap⟩ := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩ := h
  have hr : Reserved.known r regs = true := by
    simp only [regs, Reserved.known, List.all_cons, List.all_nil, Bool.and_eq_true,
      checkWord_eq, bne_iff_ne, a,b,c,d,e,f,g,i,j,k,l,m]
    decide +kernel
  have hs : records dst kernelBytes M0.bootConfig.blobBytes := by
    simp only [records, Region.atOffset, and_assoc, ramFor, kernel, blobFor]
    exact o
  rw [start, Reserved.update_eq _ _ hr, Dram.unchanged _ n, seed_eq _ _ _ hs]

def ready (r : RegMap) : Prop :=
  r.get 2 = sp ∧ r.get 8 = Collect.output ∧ r.get 9 = destination ∧
  r.get 10 = buf ∧ r.get 11 = bound ∧ r.get 18 = M0.bootConfig.limit ∧
  r.get 20 = 0x48 ∧ r.get 21 = 0

def check (r : RegMap) (save dst : Bytes) :=
  checkWord (r.get 2) sp && checkWord (r.get 8) Collect.output &&
  checkWord (r.get 9) destination && checkWord (r.get 10) buf &&
  checkWord (r.get 11) bound && checkWord (r.get 18) M0.bootConfig.limit &&
  checkWord (r.get 20) 0x48 && checkWord (r.get 21) 0 &&
  checkWord (read save 0x40 8) (rv_next% entry [370]) &&
  ram.check dst 0 && (kernel (pageUp kernelBytes)).check dst 24 && (blob (pageUp M0.bootConfig.blobBytes)).check dst 48

def inspect (s : State) : Option Unit :=
  match s.mem with
  | [a,b,c] =>
    if checkWord a.base (phys bound) && a.len == 0x60 &&
       checkWord b.base (phys destination) && b.len == 0x3000 &&
       checkWord c.base Search.gapPA && c.len == 0xf0 && check s.regs a.bytes b.bytes
    then some () else none
  | _ => none

def program := replay all indices
def rows := code all.flatten

theorem counts : program.length = 155 ∧ rows.length = 105 := by decide +kernel

theorem certificate (r : RegMap) (save dst gap : Bytes) :
    observe base (start r save dst gap) program (rv_next% base [114]) inspect = some () := by
  kernel_rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def aligned (cpu : CPU) : IProp GF := iprop%
  ∃ (r : RegMap) (save dst gap : Bytes),
    ⌜bootGP r ∧ ready r ∧ read save 0x40 8 = (rv_next% entry [370]) ∧ records dst (pageUp kernelBytes) (pageUp M0.bootConfig.blobBytes)⌝ ∗
    State.own cpu ⟨r, work save dst gap⟩

theorem sound (cpu : CPU) (s : State) (hg : bootGP s.regs) (h : inspect s = some ()) :
    s.own (GF := GF) cpu ⊢ aligned cpu := by
  obtain ⟨r, spans⟩ := s
  match spans with
  | [⟨a,n,save⟩, ⟨b,m,dst⟩, ⟨c,k,gap⟩] =>
    simp only [inspect] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩, hx⟩ := hp
    unfold aligned
    iintro H
    iexists r, save, dst, gap
    isplit
    · ipureintro
      refine ⟨hg, ?_⟩
      simp only [check, ready, records, Bool.and_eq_true, checkWord_eq, Region.check_eq,
        and_assoc] at hx ⊢
      exact hx
    unfold work
    iexact H
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

theorem align (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (save dst gap : Bytes) (hr : Collect.recorded r dst gap ∧ bootGP r) :
    path (GF := GF) cpu c base (State.own cpu ⟨r, work save dst gap⟩)
      rows (rv_next% base [114]) (aligned cpu) := by
  have ht := certificate r save dst gap
  rw [start_eq _ _ _ _ hr.1] at ht
  exact replay_path all indices (observe_boot cpu hc ht hr.2
    (keeps_replay (table := all) (by decide +kernel) indices) (sound cpu))

end M0.Regions.Normalize.Align
