import M0.RustFdtBase

/-! A checked sequence of header reads and ALU instructions. The same
operand description determines both the Sail AST and the register-file
transition. A row must carry the two decoder proofs, including the RVC
expansion, as in every other part of the boot proof. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

inductive Expr where
  | byte (unsigned : Bool) (i : Fin 40)
  | or (s t : Reg)
  | andi (s : Reg) (k : BitVec 12)
  | slli (s : Reg) (k : BitVec 6)
  | slliw (s : Reg) (k : BitVec 5)
  | srli (s : Reg) (k : BitVec 6)
  | lui (k : BitVec 20)
  | addi (s : Reg) (k : BitVec 12)

def Expr.op (d : Reg) : Expr → Op
  | .byte u i => .explicit (.LOAD (BitVec.ofNat 12 i.val, .Regidx 11, .Regidx d, u, 1))
  | .or s t => .explicit (.RTYPE (.Regidx t, .Regidx s, .Regidx d, .OR))
  | .andi s k => .explicit (.ITYPE (k, .Regidx s, .Regidx d, .ANDI))
  | .slli s k => .slli d s k
  | .slliw s k => .explicit (.SHIFTIWOP (k, .Regidx s, .Regidx d, .SLLIW))
  | .srli s k => .srli d s k
  | .lui k => .lui d k
  | .addi s k => .addi d s k

def Expr.value (h : Header) (r : RegMap) : Expr → Addr
  | .byte u i => loadValue u (h i.val)
  | .or s t => r.get s ||| r.get t
  | .andi s k => r.get s &&& BitVec.signExtend 64 k
  | .slli s k => r.get s <<< k.toNat
  | .slliw s k => BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get s) <<< k.toNat)
  | .srli s k => r.get s >>> k.toNat
  | .lui k => BitVec.signExtend 64 (k ++ 0#12)
  | .addi s k => r.get s + BitVec.signExtend 64 k

structure Move where
  d : Reg
  x : Expr
  row : Row
  hd : d ≠ 0#5
  keep : 11 ≠ d
  agrees : row.op.ast = (x.op d).ast

def move (d : Reg) (x : Expr) (row : Row)
    (hd : d ≠ 0#5 := by decide) (keep : 11 ≠ d := by decide)
    (agrees : row.op.ast = (x.op d).ast := by rfl) : Move :=
  ⟨d, x, row, hd, keep, agrees⟩

def selectMove : instruction → Option (Reg × Expr)
  | .LOAD (i, .Regidx s, .Regidx d, u, 1) =>
    if h : i.toNat < 40 then
      if s = 11 then some (d, .byte u ⟨i.toNat, h⟩) else none
    else none
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .OR) => some (d, .or s t)
  | .ITYPE (i, .Regidx s, .Regidx d, .ANDI) => some (d, .andi s i)
  | .ITYPE (i, .Regidx s, .Regidx d, .ADDI) => some (d, .addi s i)
  | .UTYPE (i, .Regidx d, .LUI) => some (d, .lui i)
  | .SHIFTIOP (i, .Regidx s, .Regidx d, .SLLI) => some (d, .slli s i)
  | .SHIFTIOP (i, .Regidx s, .Regidx d, .SRLI) => some (d, .srli s i)
  | .SHIFTIWOP (i, .Regidx s, .Regidx d, .SLLIW) => some (d, .slliw s i)
  | _ => none

open Lean Meta Elab Term MachCSL.Tactic in
elab "fdt_moves% " c:ident "[" lo:term "," hi:term "]" : term => do
  let xs ← ranges c #[lo] #[hi]
  let moves ← xs.toList.mapM fun (pc, row) => do
    let op := mkApp (mkConst ``Binary.Row.op) row
    let opt ← closedWHNF (mkApp (mkConst ``selectMove) (mkApp (mkConst ``Binary.Op.ast) op))
    unless opt.isAppOf ``Option.some do throwError "unsupported header read at PC {pc}"
    let d ← exprToSyntax (← operands (← mkAppM ``Prod.fst #[opt.appArg!]))
    let x ← exprToSyntax (← operands (← mkAppM ``Prod.snd #[opt.appArg!]))
    let r ← exprToSyntax row
    elabTerm (← `(move $d $x $r)) (some (mkConst ``Move))
  mkListLit (mkConst ``Move) moves

def Move.next (m : Move) (h : Header) (r : RegMap) : RegMap := r.set m.d (m.x.value h r)

def run (h : Header) (r : RegMap) : List Move → RegMap
  | [] => r
  | m :: tail => run h (m.next h r) tail

def code (pc : Addr) : List Move → Switch.Code
  | [] => []
  | m :: tail => (pc, m.row) :: code (m.row.npc pc) tail

def safe (pc pf : Addr) : List Move → Bool
  | [] => pc == pf
  | m :: tail => decide (fetchOK pc) && safe (m.row.npc pc) pf tail

theorem byte_ram (i : Fin 40) : inRam (bytePA i.val) 1 := by
  exact bootRam_valid.subrange bootConfig_supported.dtb_ram i.val 1
    (Nat.lt_of_lt_of_le i.isLt bootConfig_supported.valid.header)
    (Nat.le_trans i.isLt bootConfig_supported.valid.header)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem move_exec (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c) (hl : Linear (GF := GF) cpu c)
    (pc npc : Addr) (r : RegMap) (ha : r.get 11 = dtbVA) (h : Header) (F : IProp GF) (m : Move) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c m.row.op.ast pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ headerBytes h ∗ F)
      iprop(T cpu ∗ gprFile cpu (m.next h r) ∗ headerBytes h ∗ F) := by
  rw [m.agrees]
  obtain ⟨d, x, i, hd, _, _⟩ := m
  cases x with
  | byte u j => exact readByte cpu c hc hl pc npc d hd r ha h F u j.val j.isLt (byte_ram j)
  | or s t => exact ((execSpecF_or cpu _ c pc npc d s t hd r).frame _).frameL _
  | andi s k => exact ((execSpecF_andi cpu _ c pc npc k d s hd r).frame _).frameL _
  | slli s k => exact ((execSpecF_slli cpu _ c pc npc k d s hd r).frame _).frameL _
  | slliw s k => exact ((execSpecF_slliw cpu _ c pc npc k d s hd r).frame _).frameL _
  | srli s k => exact ((execSpecF_srli cpu _ c pc npc k d s hd r).frame _).frameL _
  | lui k => exact ((execSpecF_lui cpu _ c pc npc k d hd r).frame _).frameL _
  | addi s k => exact ((execSpecF_addi cpu _ c pc npc k d s hd r).frame _).frameL _

theorem read_path (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c) (hl : Linear (GF := GF) cpu c)
    (pc pf : Addr) (r : RegMap) (ha : r.get 11 = dtbVA) (h : Header) (F : IProp GF)
    (xs : List Move) (hs : safe pc pf xs = true := by decide +kernel) :
    path cpu c pc iprop(gprFile cpu r ∗ headerBytes h ∗ F)
      (code pc xs) pf iprop(gprFile cpu (run h r xs) ∗ headerBytes h ∗ F) := by
  induction xs generalizing pc r with
  | nil =>
    simp only [safe, beq_iff_eq] at hs
    subst pf
    exact done cpu c pc _
  | cons m xs ih =>
    simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hkeep : (m.next h r).get 11 = dtbVA := by
      unfold Move.next RegMap.get
      rw [ite_eq_right (by decide : (11 : Reg) ≠ 0#5), RegMap.set_other _ _ _ _ m.keep]
      exact ha
    exact step hc (move_exec cpu c hc hl pc (m.row.npc pc) r ha h F m)
      (ih _ _ hkeep hs.2) hs.1

end M0.Rust.Fdt
