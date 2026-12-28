import MachCSL.DecodeBridge
import MachCSL.WpSmodeSatpU
import MachCSL.WpSmodeRules

/-! Sail-backed instruction certificates. Decoding for rule selection is
separate from the proof fields that authorize each execution step. -/

namespace MachCSL.Binary

variable [platform : Board]
open LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode

abbrev Reg := BitVec 5
abbrev Addr := BitVec 64

/-- Instructions with a straight-line register transformer. Other forms
are kept as Sail ASTs for specialized rules. -/
inductive Op where
  | auipc (rd : Reg) (imm : BitVec 20)
  | lui (rd : Reg) (imm : BitVec 20)
  | addi (rd rs : Reg) (imm : BitVec 12)
  | ori (rd rs : Reg) (imm : BitVec 12)
  | slli (rd rs : Reg) (imm : BitVec 6)
  | srli (rd rs : Reg) (imm : BitVec 6)
  | add (rd rs rt : Reg)
  | sub (rd rs rt : Reg)
  | and (rd rs rt : Reg)
  | branch (b : bop) (rs rt : Reg) (imm : BitVec 13)
  | sd (base src : Reg)
  /-- Used only with an explicit execution proof at a control transfer.
  The automatic fall-through check rejects this constructor. -/
  | explicit (i : instruction)

def Op.ast : Op → instruction
  | .explicit i => i
  | .auipc d i => .UTYPE (i, .Regidx d, .AUIPC)
  | .lui d i => .UTYPE (i, .Regidx d, .LUI)
  | .addi d s i => .ITYPE (i, .Regidx s, .Regidx d, .ADDI)
  | .ori d s i => .ITYPE (i, .Regidx s, .Regidx d, .ORI)
  | .slli d s i => .SHIFTIOP (i, .Regidx s, .Regidx d, .SLLI)
  | .srli d s i => .SHIFTIOP (i, .Regidx s, .Regidx d, .SRLI)
  | .add d s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .ADD)
  | .sub d s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SUB)
  | .and d s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .AND)
  | .branch b s t i => .BTYPE (i, .Regidx t, .Regidx s, b)
  | .sd s t => .STORE (0#12, .Regidx t, .Regidx s, 8)

def Op.next (pc : Addr) (r : RegMap) : Op → RegMap
  | .auipc d i => r.set d (pc + BitVec.signExtend 64 (i ++ 0#12))
  | .lui d i => r.set d (BitVec.signExtend 64 (i ++ 0#12))
  | .addi d s i => r.set d (r.get s + BitVec.signExtend 64 i)
  | .ori d s i => r.set d (r.get s ||| BitVec.signExtend 64 i)
  | .slli d s i => r.set d (r.get s <<< i.toNat)
  | .srli d s i => r.set d (r.get s >>> i.toNat)
  | .add d s t => r.set d (r.get s + r.get t)
  | .sub d s t => r.set d (r.get s - r.get t)
  | .and d s t => r.set d (r.get s &&& r.get t)
  | .branch .. | .sd .. | .explicit .. => r

def Op.valid (pc : Addr) (r : RegMap) : Op → Prop
  | .explicit _ => False
  | .auipc d _ | .lui d _ | .addi d .. | .ori d .. | .slli d .. | .srli d ..
  | .add d .. | .sub d .. | .and d .. => d ≠ 0#5
  | .branch b s t i => s ≠ 0#5 ∧ (pc + BitVec.signExtend 64 i).toNat % 2 = 0 ∧
      bcond b (r.get s) (r.get t) = false
  | .sd s _ => inRam (r.get s) 8 ∧ (r.get s).toNat % 8 = 0

def Op.writes (r : RegMap) : Op → List (Addr × Addr)
  | .sd s t => [(r.get s, r.get t)]
  | _ => []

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

instance (pc : Addr) (r : RegMap) (op : Op) : Decidable (op.valid pc r) := by
  cases op <;> unfold Op.valid <;> infer_instance

def checks (pc : Addr) (r : RegMap) : List Row → Bool
  | [] => true
  | i :: tail => decide (inRam pc 4 ∧ pc.toNat % 2 = 0 ∧ i.op.valid pc r) &&
      checks (i.npc pc) (i.op.next pc r) tail

def writes (pc : Addr) (r : RegMap) : List Row → List (Addr × Addr)
  | [] => []
  | i :: tail => i.op.writes r ++ writes (i.npc pc) (i.op.next pc r) tail

def finalRegs (pc : Addr) (r : RegMap) : List Row → RegMap
  | [] => r
  | i :: tail => finalRegs (i.npc pc) (i.op.next pc r) tail

def finalPC (pc : Addr) : List Row → Addr
  | [] => pc
  | i :: tail => finalPC (i.npc pc) tail


/-- Decode a candidate on the machine reference map and expand compressed
instructions. A Row must additionally check the supervisor map and well-formedness. -/
noncomputable def decodeWord (w : BitVec 32) : Option instruction := do
  if rvcEncoding (low w) then
    let some (i, true) := runRead drefM (ext_decode_compressed (low w)) | none
    match execute i with
    | .pure (.ExecuteAs j) => some j
    | _ => none
  else
    let some (i, true) := runRead drefM (ext_decode w) | none
    some i

def classify : instruction → Op
  | .UTYPE (i, .Regidx d, .AUIPC) => .auipc d i
  | .UTYPE (i, .Regidx d, .LUI) => .lui d i
  | .ITYPE (i, .Regidx s, .Regidx d, .ADDI) => .addi d s i
  | .ITYPE (i, .Regidx s, .Regidx d, .ORI) => .ori d s i
  | .SHIFTIOP (i, .Regidx s, .Regidx d, .SLLI) => .slli d s i
  | .SHIFTIOP (i, .Regidx s, .Regidx d, .SRLI) => .srli d s i
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .ADD) => .add d s t
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SUB) => .sub d s t
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .AND) => .and d s t
  | .BTYPE (i, .Regidx t, .Regidx s, b) => .branch b s t i
  | .STORE (i, .Regidx t, .Regidx s, 8) =>
    if i = 0 then .sd s t else .explicit (.STORE (i, .Regidx t, .Regidx s, 8))
  | i => .explicit i

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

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

end MachCSL.Binary
