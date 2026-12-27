import M0.Boot.BootProof
import MachCSL.BootMemory

/-! Independent checks of the physical bytes required at handoff and of
the register map returned by the Iris continuation. -/

namespace M0
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open MachCSL LeanRV64D

def barePCs (pc : PAddr) : List Bare.Row → List PAddr
  | [] => []
  | i :: tail => pc :: barePCs (i.npc pc) tail

/-- The same four-byte windows used by `Image.bootMemory`. Compressed
instructions can share bytes with the following instruction. -/
def fetchPCs : List PAddr :=
  barePCs Bare.entryPC Bare.prefixRows ++ Switch.rows.map Prod.fst ++ [highPA]

def ownedWords : List PAddr := KA.rootPageTable :: bootStores.map Prod.fst

def apart (a : PAddr) (n : Nat) (b : PAddr) (m : Nat) : Prop :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat

instance (a b : PAddr) (n m : Nat) : Decidable (apart a n b m) := by
  unfold apart; infer_instance

/-- Every exclusively owned word is disjoint from all other owned words
and from every persistent code byte. -/
theorem separated :
    ownedWords.Pairwise (fun a b => apart a 8 b 8) ∧
    ∀ a ∈ ownedWords, ∀ pc ∈ fetchPCs, apart a 8 pc 4 := by
  constructor
  · decide +kernel
  · have h : ownedWords.all (fun a => fetchPCs.all (fun pc => decide (apart a 8 pc 4))) = true := by
      decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem fetch_count : fetchPCs.length = 68 := by decide +kernel

variable [platform : Board]

def Image.initialBytes (img : Image) (a : PAddr) (n : Nat) (w : BitVec (8 * n)) : Bool :=
  (List.range n).all fun j =>
    let p := a + BitVec.ofNat 64 j
    decide (inRam p 1) && img.boot.byte p.toNat == nthByte w j

def Image.layoutOK (img : Image) : Bool :=
  (fetchPCs.all fun pc =>
    img.initialBytes pc 4 (img.word pc.toNat) &&
    img.segments.any fun s => (s.flags &&& 1) == 1 && s.pa ≤ pc.toNat &&
      pc.toNat + 4 ≤ s.pa + s.filesz) &&
  (ownedWords.all fun a =>
    img.initialBytes a 8 (img.pte [] a) && a.toNat % 8 == 0 &&
    img.segments.any fun s => (s.flags &&& 4) == 4 && s.pa ≤ a.toNat &&
      a.toNat + 8 ≤ s.pa + s.memsz && (a == KA.rootPageTable || (s.flags &&& 2) == 2))

private theorem initial_read_bytes (img : Image) (a : PAddr) (n : Nat) (w : BitVec (8 * n))
    (h : img.initialBytes a n w = true) (σ : MState) (hb : bootFacts img.boot σ)
    (agent : Agent) (view : Nat) : σ.mem.readBytes agent view a n w := by
  rw [Image.initialBytes, List.all_eq_true] at h
  intro j hj
  have hp := h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rw [hb.read, ite_eq_left hp.1, hp.2]

theorem Image.boot_reads (img : Image) (h : img.layoutOK = true)
    (σ : MState) (hb : bootFacts img.boot σ) (agent : Agent) (view : Nat) :
    (∀ pc ∈ fetchPCs, σ.mem.readBytes agent view pc 4 (img.word pc.toNat)) ∧
    (∀ a ∈ ownedWords, σ.mem.readBytes agent view a 8 (img.pte [] a)) := by
  simp only [layoutOK, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun pc hpc => initial_read_bytes img pc 4 _ (h.1 pc hpc).1 σ hb agent view,
    fun a ha => initial_read_bytes img a 8 _ (h.2 a ha).1.1 σ hb agent view⟩

/-- Compare the full architectural GPR file, both PCs and the translation
register with the symbolic postcondition. This is a regression check,
independent of the Iris derivation. -/
def ExitMatches (initial out : RegFile) : Prop :=
  hartGprs out = gprList (finalRegs (handoffRegs initial)) ∧
  out .PC = highPC + 4 ∧ out .nextPC = highPC + 4 ∧
  out .satp = (Switch.enabled (MConf.ofRegs initial)).satp

instance (initial out : RegFile) : Decidable (ExitMatches initial out) := by
  unfold ExitMatches
  infer_instance

noncomputable def Image.exitOK (img : Image) : Bool :=
  match img.handoff, img.afterSwitch with
  | some initial, some (_, out) => decide (ExitMatches initial out)
  | _, _ => false

omit platform in
theorem Image.exit_matches (img : Image) (h : img.exitOK = true) :
    ∃ initial t out, img.handoff = some initial ∧ img.afterSwitch = some (t, out) ∧
      ExitMatches initial out := by
  unfold Image.exitOK at h
  cases ho : img.handoff with
  | none => rw [ho] at h; contradiction
  | some initial =>
    cases he : img.afterSwitch with
    | none => rw [ho, he] at h; contradiction
    | some pair =>
      obtain ⟨t, out⟩ := pair
      rw [ho, he] at h
      exact ⟨initial, t, out, rfl, rfl, of_decide_eq_true h⟩

end M0
