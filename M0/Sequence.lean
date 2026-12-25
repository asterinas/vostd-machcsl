import M0.Bare

/-! Composition of verified Bare-mode instruction rows. The ELF check is
separate so changes to the binary do not force a rebuild of the proofs. -/

namespace M0.Bare
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

private abbrev low (w : BitVec 32) := BitVec.extractLsb' 0 16 w

/-- Every entry records the four bytes starting at the PC, including the
overlapping window for a compressed instruction. -/
structure Row where
  word : BitVec 32
  op : Op
  rvc : Bool
  wf : instrWf op.ast
  encoding : rvcEncoding (low word) = rvc
  decode : if rvc then
      ∃ i, runRead drefM (ext_decode_compressed (low word)) = some (i, true) ∧
        runRead drefS (ext_decode_compressed (low word)) = some (i, true) ∧
        execute i = pure (ExecutionResult.ExecuteAs op.ast)
    else
      runRead drefM (ext_decode word) = some (op.ast, true) ∧
      runRead drefS (ext_decode word) = some (op.ast, true)

def base (w : BitVec 32) (op : Op)
    (hwf : instrWf op.ast := by rfl)
    (he : rvcEncoding (low w) = false := by rfl)
    (hm : runRead drefM (ext_decode w) = some (op.ast, true) := by with_unfolding_all rfl)
    (hs : runRead drefS (ext_decode w) = some (op.ast, true) := by with_unfolding_all rfl) : Row :=
  ⟨w, op, false, hwf, he, ⟨hm, hs⟩⟩

def short (w : BitVec 32) (raw : instruction) (op : Op)
    (hwf : instrWf op.ast := by rfl)
    (he : rvcEncoding (low w) = true := by rfl)
    (hm : runRead drefM (ext_decode_compressed (low w)) = some (raw, true) := by with_unfolding_all rfl)
    (hs : runRead drefS (ext_decode_compressed (low w)) = some (raw, true) := by with_unfolding_all rfl)
    (hx : execute raw = pure (ExecutionResult.ExecuteAs op.ast) := by with_unfolding_all rfl) : Row :=
  ⟨w, op, true, hwf, he, ⟨raw, hm, hs, hx⟩⟩

def Row.npc (i : Row) (pc : Addr) := pc + instrLen i.rvc

def matchesELF (img : Image) (pc : Addr) : List Row → Bool
  | [] => true
  | i :: tail => img.word pc.toNat == i.word && matchesELF img (i.npc pc) tail

instance (pc : Addr) (r : RegMap) (op : Op) : Decidable (op.valid pc r) := by
  cases op <;> unfold Op.valid <;> infer_instance

def checks (pc : Addr) (r : RegMap) : List Row → Bool
  | [] => true
  | i :: tail => decide (inRam pc 4 ∧ pc.toNat % 2 = 0 ∧ i.op.valid pc r) &&
      checks (i.npc pc) (i.op.next pc r) tail

def writes (pc : Addr) (r : RegMap) : List Row → Stores
  | [] => []
  | i :: tail => i.op.writes r ++ writes (i.npc pc) (i.op.next pc r) tail

def finalRegs (pc : Addr) (r : RegMap) : List Row → RegMap
  | [] => r
  | i :: tail => finalRegs (i.npc pc) (i.op.next pc r) tail

def finalPC (pc : Addr) : List Row → Addr
  | [] => pc
  | i :: tail => finalPC (i.npc pc) tail

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def text (img : Image) (pc : Addr) : List Row → IProp GF
  | [] => iprop(emp)
  | i :: tail => iprop(imgBytes pc 4 (img.word pc.toNat) ∗ text img (i.npc pc) tail)

theorem Row.instrAt (i : Row) (pc pa : Addr) (hram : inRam pa 4) (heven : pc.toNat % 2 = 0)
    (hal : pa.toNat % 4 = pc.toNat % 4) :
    imgBytes pa 4 i.word ⊢ instrX (GF := GF) pc pa i.rvc i.op.ast := by
  obtain ⟨w, op, rvc, hwf, he, hd⟩ := i
  unfold instrX
  iintro Himg
  cases rvc with
  | false =>
    change _ ∧ _ at hd
    iexists FetchResult.F_Base w
    simp only [instrBytesX, decodesTo]
    iframe Himg
    ipureintro
    exact ⟨rfl, hwf, ⟨hram, heven, hal, he⟩, decodesAll32_bridge _ _ hd.1 hd.2⟩
  | true =>
    simp only [ite_true] at hd
    obtain ⟨raw, hm, hs, hx⟩ := hd
    iexists FetchResult.F_RVC (low w)
    simp only [instrBytesX, decodesTo]
    isplit
    · ipureintro; rfl
    isplit
    · ipureintro; exact hwf
    isplitl [Himg]
    · isplit
      · ipureintro; exact ⟨hram, heven, hal, he⟩
      by_cases h : pc.toNat % 4 = 0
      · ileft
        isplit
        · ipureintro; exact h
        iexists w
        iframe Himg
        ipureintro; rfl
      · iright
        isplit
        · ipureintro; omega
        icases imgBytes_split4 pa w $$ Himg with ⟨Hlo, _⟩
        iexact Hlo
    · ipureintro; exact ⟨raw, decodesAll16_bridge _ _ hm hs, hx⟩

theorem Row.instr (i : Row) (pc : Addr) (hram : inRam pc 4) (heven : pc.toNat % 2 = 0) :
    imgBytes pc 4 i.word ⊢ instrX (GF := GF) pc pc i.rvc i.op.ast :=
  i.instrAt pc pc hram heven rfl

end M0.Bare
