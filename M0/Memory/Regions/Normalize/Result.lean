import M0.Memory.Regions.Normalize.Merge

/-! All six records have checked starts, lengths and byte-sized tags.
The input and output arrays may disagree on padding. -/
namespace M0.Regions.Normalize.Merge
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def contents (xs : Bytes) (rs : List Region) :=
  checkWord (read xs 0x3000 8) (BitVec.ofNat 64 rs.length) &&
    (List.range rs.length).all fun i =>
      if hi : i < rs.length then rs[i].check xs (i * 24) else false

theorem contents_eq (xs : Bytes) (rs : List Region) :
    contents xs rs = true ↔ encodes xs rs := by
  simp only [contents, encodes, Bool.and_eq_true, checkWord_eq, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have ht := h i hi
    rw [dite_eq_left hi, Region.check_eq] at ht
    exact ht
  rw [dite_eq_left hi, Region.check_eq]
  exact h i hi

def check (r : RegMap) :=
  checkWord (r.get 1) afterMerge && checkWord (r.get 2) sp &&
  checkWord (r.get 10) Collect.output && checkWord (r.get 11) tmp &&
  checkWord (r.get 12) 0x3008

def inspectFor (cfg : BootConfig) (s : State) : Option Unit :=
  match s.mem with
  | [a,b] =>
    if checkWord a.base (phys tmp) && a.len == 0x3008 &&
       checkWord b.base (phys destination) && b.len == 0x3000 &&
       check s.regs && contents a.bytes (layoutFor cfg).regions
    then some () else none
  | _ => none

/-- The schedule may depend on the ordering of endpoints. Recheck
it for a new configuration before using the machine-level rule. -/
def MergeOK (b : BootConfig) : Prop :=
  ∀ (r : RegMap) (xs dst : Bytes),
    observe afterCopy (startFor b r xs dst) program Copy.entry (inspectFor b) = some ()

set_option maxRecDepth 65536 in
theorem certificate : MergeOK bootConfig := by
  intro r xs dst
  rw [observe, through]
  kernel_rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (cpu : CPU) (b : BootConfig := bootConfig) : IProp GF := iprop%
  ∃ (r : RegMap) (xs dst : Bytes), ⌜bootGP r ∧ ready r ∧ encodes xs (layoutFor b).regions⌝ ∗
    State.own cpu ⟨r, work xs dst⟩

theorem sound {b : BootConfig} (cpu : CPU) (s : State) (hg : bootGP s.regs) (h : inspectFor b s = some ()) :
    s.own (GF := GF) cpu ⊢ result cpu b := by
  obtain ⟨r, spans⟩ := s
  match spans with
  | [⟨a,n,xs⟩, ⟨b,m,dst⟩] =>
    simp only [inspectFor] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, contents_eq] at hp
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hr⟩,hc⟩ := hp
    unfold result
    iintro H
    iexists r, xs, dst
    isplit
    · ipureintro
      refine ⟨hg, ?_, hc⟩
      simp only [check, ready, Bool.and_eq_true, checkWord_eq, and_assoc] at hr ⊢
      exact hr
    unfold work
    iexact H
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem MergeOK.execute {b : BootConfig} (ok : MergeOK b)
    (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs dst : Bytes) (hr : Reserved.known r (liveFor b) = true)
    (hd : records dst (pageUp kernelBytes) (pageUp b.blobBytes) b) (hg : bootGP r) :
    path (GF := GF) cpu c afterCopy (State.own cpu ⟨r, work xs dst⟩)
      rows Copy.entry (result cpu b) := by
  have ht := ok r xs dst
  rw [startFor, Reserved.update_eq _ _ hr, seedFor_eq _ _ _ _ hd] at ht
  exact replay_path all indices (observe_boot cpu hc ht hg
    (keeps_replay (table := all) (by decide +kernel) indices) (sound cpu))

theorem merge (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs dst : Bytes) (hr : Reserved.known r live = true)
    (hd : records dst (pageUp kernelBytes) (pageUp M0.bootConfig.blobBytes)) (hg : bootGP r) :
    path (GF := GF) cpu c afterCopy (State.own cpu ⟨r, work xs dst⟩)
      rows Copy.entry (result cpu) :=
  certificate.execute cpu hc r xs dst hr hd hg

end M0.Regions.Normalize.Merge
