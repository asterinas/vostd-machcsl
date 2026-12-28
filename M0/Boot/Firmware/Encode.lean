import M0.Boot.Firmware.Overlay

/-! Produce decoded rows for both configurable instructions in the
reset stub. The proofs cover all immediate bit patterns and use both
Sail decode contexts. The arithmetic lemmas below specify when the
sign-extended values agree with the requested physical arguments. -/
namespace M0.Reset
open MachCSL M0.Bare LeanRV64D LeanRV64D.Functions
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open Lean Meta Elab Tactic in
/-- The generated Sail decoder tries a list of cases, each continuing
on a failed match. Generalize the unvisited continuation before
simplifying the first cases. The original goal is solved by applying
the resulting proof to that exact continuation. -/
local elab "decoder_prefix " count:num : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some (_,lhs,rhs) := target.eq? | throwError "expected an equality {target}"
    unless lhs.isAppOf ``runRead do throwError "expected the decoder read interpreter"
    let decode := lhs.appArg!
    unless decode.isAppOf ``ext_decode do throwError "expected the Sail decoder"
    let some decoder := (← getConstInfo ``encdec_backwards).value? | throwError "no decoder body"
    let body := (mkApp decoder decode.appArg!).headBeta.consumeMData
    let .letE _ _ value expr _ := body | throwError "unexpected decoder body"
    let head := expr.instantiate1 value
    let rec splitPrefix (n : Nat) (e rest : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
      match n with
      | 0 => return (rest,e)
      | n+1 =>
        let e := e.consumeMData
        unless e.isAppOf ``Bind.bind do throwError "unexpected decoder case"
        let k := e.appArg!.consumeMData
        unless k.isLambda do throwError "expected a case continuation"
        let cases := k.bindingBody!.consumeMData
        unless cases.isApp do throwError "expected an option match"
        let no := cases.appArg!.consumeMData
        unless no.isLambda do throwError "expected a fallback branch"
        let (p,r) ← splitPrefix n no.bindingBody! rest
        let branch := mkApp cases.appFn! (no.updateLambdaE! no.bindingDomain! p)
        return (mkApp e.appFn! (k.updateLambdaE! k.bindingDomain! branch),r)
    let ty ← inferType decode
    let (result,tail) ← withLocalDeclD `fallback ty fun rest => do
      let (front,tail) ← splitPrefix count.getNat head rest
      if tail.hasLooseBVars then throwError "continuation depends on a preceding match"
      let result ← mkForallFVars #[rest] (← mkEq (mkApp lhs.appFn! front) rhs)
      return (result,tail)
    let proof ← mkFreshExprSyntheticOpaqueMVar result
    goal.assign (mkApp proof tail)
    replaceMainGoal [proof.mvarId!]

private theorem different {n : Nat} {x y : BitVec n} (i : Nat)
    (bit : x.getLsbD i ≠ y.getLsbD i) : (x == y) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,beq_iff_eq]
  intro eq
  exact bit (congrArg (fun w => w.getLsbD i) eq)

private theorem fullWord {n m : Nat} {x : BitVec n} {y : BitVec m} (len : 2 ≤ m)
    (low : y.extractLsb' 0 2 = 3#2) :
    LeanRV64D.not (Sail.BitVec.extractLsb ((x ++ y).extractLsb' 0 16) 1 0 == 3#2) = false := by
  have same : Sail.BitVec.extractLsb ((x ++ y).extractLsb' 0 16) 1 0 = y.extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold Sail.BitVec.extractLsb BitVec.extractLsb
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
      ite_eq_left (by omega),BitVec.getLsbD_extractLsb']
    simp [show j < 16 by omega]
  rw [same,low]
  rfl

-- The first three cases include U-type instructions. ADDI is reached
-- after the subsequent jump and branch cases, at the seventh case.
private theorem highDecode (x : BitVec 20) (mode : Bool) :
    runRead (if mode then drefM else drefS) (ext_decode (x ++ 0x597#12)) =
      some (instruction.UTYPE (x, .Regidx 11, .AUIPC),true) := by
  have a : (Sail.BitVec.extractLsb (x ++ 0x597#12) 14 0 == 0x6013#15) = false := by
    apply different 2
    unfold Sail.BitVec.extractLsb BitVec.extractLsb
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,ite_eq_left (by decide)]
    decide
  have b : (Sail.BitVec.extractLsb (x ++ 0x597#12) 19 0 == 0x33#20) = false := by
    apply different 2
    unfold Sail.BitVec.extractLsb BitVec.extractLsb
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,ite_eq_left (by decide)]
    decide
  have c : (((x ++ 0x597#12) : BitVec 32) == 0x100000F#32) = false := by
    apply different 3
    rw [BitVec.getLsbD_append,ite_eq_left (by decide)]
    decide
  have d : Sail.BitVec.extractLsb (x ++ 0x597#12) 11 0 = 0x597#12 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have e : Sail.BitVec.extractLsb (x ++ 0x597#12) 6 0 = 0x17#7 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have f : Sail.BitVec.extractLsb (x ++ 0x597#12) 11 7 = 11#5 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have g : Sail.BitVec.extractLsb (x ++ 0x597#12) 31 12 = x := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  decoder_prefix 3
  intro fallback
  simp only [a,b,c,d,e,f,g,Bool.and_false]
  cases mode <;> with_unfolding_all rfl

private theorem hartDecode (x : BitVec 12) (mode : Bool) :
    runRead (if mode then drefM else drefS) (ext_decode (x ++ 0x00513#20)) =
      some (instruction.ITYPE (x, .Regidx 0, .Regidx 10, .ADDI),true) := by
  have a : (Sail.BitVec.extractLsb (x ++ 0x00513#20) 14 0 == 0x6013#15) = false := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have b : (Sail.BitVec.extractLsb (x ++ 0x00513#20) 19 0 == 0x33#20) = false := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have c : (((x ++ 0x00513#20) : BitVec 32) == 0x100000F#32) = false := by
    apply different 2
    rw [BitVec.getLsbD_append,ite_eq_left (by decide)]
    decide
  have d : Sail.BitVec.extractLsb (x ++ 0x00513#20) 11 0 = 0x513#12 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have e : Sail.BitVec.extractLsb (x ++ 0x00513#20) 6 0 = 0x13#7 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have f : Sail.BitVec.extractLsb (x ++ 0x00513#20) 11 7 = 10#5 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have g : Sail.BitVec.extractLsb (x ++ 0x00513#20) 31 20 = x := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have h : Sail.BitVec.extractLsb (x ++ 0x00513#20) 19 15 = 0#5 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  have i : Sail.BitVec.extractLsb (x ++ 0x00513#20) 14 12 = 0#3 := by
    unfold Sail.BitVec.extractLsb
    bv_normalize
  decoder_prefix 7
  intro fallback
  simp only [a,b,c,d,e,f,g,h,i,Bool.and_false]
  cases mode <;> with_unfolding_all rfl

/-- The ADDI and AUIPC immediates are the only variable bits. -/
def encoded (hart : BitVec 12) (upper : BitVec 20) : Args where
  hartImm := hart
  upper := upper
  hartRow := base (hart ++ 0x00513#20) (.addi 10 0 hart) rfl
    (fullWord (by decide) rfl)
    (hartDecode hart true) (hartDecode hart false)
  highRow := base (upper ++ 0x597#12) (.auipc 11 upper) rfl
    (fullWord (by decide) rfl)
    (highDecode upper true) (highDecode upper false)
  hartOp := rfl
  highOp := rfl
  hartBase := rfl
  highBase := rfl

/-- Encode the physical hart and the page offset from the firmware.
The lower AUIPC adjustment is fixed by the PC of the second row. -/
def forBoot (hid : Nat) (pa : PAddr) : Args :=
  encoded (BitVec.ofNat 12 hid) (BitVec.ofNat 20 ((pa.toNat - pc.toNat) / 4096))

theorem forBoot_hid {hid : Nat} (pa : PAddr) (bound : hid < 2^11) :
    (forBoot hid pa).hid.toNat = hid := by
  change (BitVec.signExtend 64 (BitVec.ofNat 12 hid)).toNat = hid
  rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem forBoot_blob (hid : Nat) {pa : PAddr} (lo : pc.toNat ≤ pa.toNat)
    (hi : pa.toNat < 2^32) (aligned : pa.toNat % 4096 = 0) :
    (forBoot hid pa).blob = pa := by
  let off := pa.toNat - pc.toNat
  let word : BitVec 32 := (BitVec.ofNat 20 (off / 4096)) ++ 0#12
  have start : pc.toNat = 2^31 := by decide
  have value : word.toNat = off := by
    unfold word off
    rw [BitVec.toNat_append,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    simp only [Nat.zero_mod,Nat.or_zero]
    omega
  have ext : (word.signExtend 64).toNat = off := by
    rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,value]
    simp only [decide_eq_true_eq]
    unfold off
    split <;> omega
  have adjust : 0x80000050#64 + BitVec.signExtend 64 0xfb0#12 = pc := by decide
  change 0x80000050#64 + word.signExtend 64 + BitVec.signExtend 64 0xfb0#12 = pa
  rw [BitVec.add_assoc,BitVec.add_comm (word.signExtend 64),← BitVec.add_assoc,adjust]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,ext]
  unfold off
  omega

end M0.Reset
