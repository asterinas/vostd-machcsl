import M0.Certificates.Family.Queries.Segments.Spec

/-! The linked nodeFind routine jumps back into a previous block on
successive FDT_NOP tokens. Every byte must be readable and outside the
protected DTB fields. The result is the ordinary guarded family trace. -/
namespace M0.Runtime.Reloc.Family.Queries.Nop
open MachCSL M0.Early M0.Bare M0.Mapped

def restart := rv_pc% KA.nodeFind [362]
def readToken := rv_pc% KA.nodeFind [363]

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {p n : PAddr} {cs : Cells}

/-- A big-endian FDT_NOP assembled in a little-endian register. -/
def mark : PAddr := 0x04000000

def cursor (r : Regs) (cs : Cells) (p n : PAddr) : Model :=
  ⟨(((r.set 10 (.lit n)).set 11 (.ptr p)).set 12 (.lit mark)).set 13 (.lit 7),cs⟩

def scratch (r : Regs) : Regs :=
  (((r.set 14 (.lit mark)).set 15 (.lit mark)).set 16 (.lit mark)).set 17 (.lit 0)

def byte (mask : Mask) (d : Data) (cs : Cells) (op : Load) (p : PAddr) (x : Value) : Prop :=
  mask.outside p.toNat op.width ∧ fetch d cs op (.ptr p) = some x

def token (mask : Mask) (d : Data) (cs : Cells) (p : PAddr) : Prop :=
  byte mask d cs .lbu (p+1) (.lit 0) ∧
  byte mask d cs .lbu (p+2) (.lit 0) ∧
  byte mask d cs .lb (p+3) (.lit 4) ∧
  byte mask d cs .lbu (p+0) (.lit 0)

private theorem enter (r : Regs) (ok : bcond .BGE 7 n = false) :
    Family.step mask d restart (cursor r cs p n) = some (readToken,cursor r cs p n) := by
  change some ((if bcond .BGE 7 n then restart+56 else readToken),cursor r cs p n) = _
  rw [ok]
  rfl

private theorem byteStep {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (op : Load) (rd : BitVec 5) (off : BitVec 12) (x : Value)
    (h : byte mask d cs op (p + off.signExtend 64) x)
    (ptr : r.get 11 = .ptr p := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load op rd 11 off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by
    rw [kind,permits]
    simp only [ptr,Value.add,decide_eq_true h.1]
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  have stepOk : act d i.pc (i.row.npc i.pc) ⟨r,cs⟩ (.load op rd 11 off) =
      some (i.row.npc i.pc,⟨r.set rd x,cs⟩) := by
    rw [act,ite_eq_left nz,ptr]
    change (fetch d cs op (.ptr (p + off.signExtend 64))).bind
      (fun v => some (i.row.npc i.pc,Model.mk (r.set rd v) cs)) = _
    rw [h.2]
    rfl
  rw [stepOk]
  rfl

private theorem addStep {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (rd : BitVec 5) (off : BitVec 12) (x : Value)
    (add : (r.get rd).add (.lit (off.signExtend 64)) = some x := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core (.simple (.addi rd rd off)) := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,Regs.core,Regs.simple,Regs.write,ite_eq_left nz,add,Option.bind_some,
    Value.force_eq,Option.map_some]

private def packed (r : Regs) (p n : PAddr) (cs : Cells) : Regs :=
  let a := ((((cursor r cs p n).regs.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit 4)).set 17 (.lit 0)
  let b := ((a.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit mark)
  ((b.set 14 (.lit 0)).set 15 (.lit mark)).set 14 (.lit mark)

private def commitPC := rv_pc% KA.nodeFind [373]
private def suffixCode := rv_sites% KA.snapshot [commitPC,rv_pc% KA.nodeFind [376]]

private theorem commit (r : Regs) :
    Family.sites mask d commitPC ⟨packed r p n cs,cs⟩ suffixCode =
      some (restart,cursor (scratch r) cs (p+4) (n+(-4))) := by
  unfold suffixCode
  rw [addStep 11 4 (.ptr (p+4)),addStep 10 0xffc (.lit (n+(-4)))]
  let out := ((packed r p n cs).set 11 (.ptr (p+4))).set 10 (.lit (n+(-4)))
  change some (restart,Model.mk out cs) = _
  have registers : out = (cursor (scratch r) cs (p+4) (n+(-4))).regs := by
    funext j
    simp [out,packed,cursor,scratch,Regs.set]
    by_cases h10 : j = 10#5
    · simp [h10]
    by_cases h11 : j = 11#5
    · simp [h11]
    by_cases h12 : j = 12#5
    · simp [h12]
    by_cases h13 : j = 13#5
    · simp [h13]
    by_cases h14 : j = 14#5
    · simp [h14]
    by_cases h15 : j = 15#5
    · simp [h15]
    by_cases h16 : j = 16#5
    · simp [h16]
    by_cases h17 : j = 17#5
    · simp [h17]
    simp only [h10,h11,h12,h13,h14,h15,h16,h17,ite_false]
  rw [registers]
  rfl

private def bodyCode := rv_sites% KA.snapshot [readToken,rv_pc% KA.nodeFind [376]]

private theorem consume (r : Regs) (h : token mask d cs p) :
    Family.step mask d readToken (cursor r cs p n) =
      some (restart,cursor (scratch r) cs (p+4) (n+(-4))) := by
  change Family.sites mask d readToken ⟨(cursor r cs p n).regs,cs⟩ bodyCode = _
  unfold bodyCode
  rw [byteStep .lbu 14 1 (.lit 0) h.1,byteStep .lbu 15 2 (.lit 0) h.2.1,
    byteStep .lb 16 3 (.lit 4) h.2.2.1,byteStep .lbu 17 0 (.lit 0) h.2.2.2]
  exact commit r

def pos (p : PAddr) (i : Nat) := p + BitVec.ofNat 64 (4 * i)
def left (n : PAddr) (i : Nat) := n - BitVec.ofNat 64 (4 * i)
def after (r : Regs) (i : Nat) := if i = 0 then r else scratch r

omit [Stack.Window] in
theorem room {k : Nat} (len : 4 * k + 4 ≤ n.toNat) (top : n.toNat < 2^63) (i : Nat) (hi : i < k) :
    bcond .BGE 7 (left n i) = false := by
  have small : (BitVec.ofNat 64 (4 * i)).toNat = 4 * i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rest : (left n i).toNat = n.toNat - 4 * i := by
    rw [left,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,small]; omega),small]
  have lt : (7 : PAddr).slt (left n i) = true := by
    rw [BitVec.slt_iff_toInt_lt]
    change 7 < (left n i).toInt
    rw [BitVec.toInt_eq_toNat_cond,rest]
    split <;> omega
  rw [bcond,lt]
  rfl

/-- Two checked blocks per token for any count, including zero.
Only the four scratch registers and the two cursor words can change. -/
theorem loop (r : Regs) (k : Nat)
    (enough : ∀ i < k, bcond .BGE 7 (left n i) = false)
    (bytes : ∀ i < k, token mask d cs (pos p i)) :
    Family.run mask d restart (cursor r cs p n) (2 * k) =
      some (restart,cursor (after r k) cs (pos p k) (left n k)) := by
  induction k with
  | zero => simp [Family.run,after,left,pos]
  | succ k ih =>
    rw [Nat.mul_succ,run_split,ih (fun i h => enough i (by omega)) (fun i h => bytes i (by omega)),
      Option.bind_some,Family.run,enter _ (enough k (by omega)),Option.bind_some,
      Family.run,consume _ (bytes k (by omega)),Option.bind_some,Family.run]
    have old : scratch (after r k) = after r (k+1) := by
      simp only [after,Nat.succ_ne_zero,ite_false]
      split
      · rfl
      funext j
      simp only [scratch,Regs.set]
      repeat' (split; · rfl)
      rfl
    have stepP : pos p (k+1) = pos p k + 4 := by
      rw [pos,pos,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    have stepN : left n (k+1) = left n k + (-4) := by
      rw [left,left,Nat.mul_succ,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_eq_add_neg (_ - _)]
      rfl
    rw [old,stepP,stepN]

instance (mask : Mask) (d : Data) (cs : Cells) (p : PAddr) :
    Decidable (token mask d cs p) := by
  unfold token byte
  infer_instance

/-- Stop before a protected, unreadable, or non-NOP token. The limit
also bounds proposals on malformed input. -/
private def scan (mask : Mask) (d : Data) (cs : Cells) (p : PAddr) : Nat → Nat → Nat
  | i,0 => i
  | i,fuel+1 => if token mask d cs (pos p i) then scan mask d cs p (i+1) fuel else i

private theorem scan_ok (i fuel : Nat) :
    let k := scan mask d cs p i fuel
    i ≤ k ∧ k ≤ i + fuel ∧ ∀ j, i ≤ j → j < k → token mask d cs (pos p j) := by
  induction fuel generalizing i with
  | zero => simp [scan]; intro j a b; omega
  | succ fuel ih =>
    dsimp only
    rw [scan]
    split
    · rename_i yes
      obtain ⟨lo,hi,h⟩ := ih (i+1)
      refine ⟨by omega,by omega,?_⟩
      intro j a b
      by_cases e : i = j
      · exact e ▸ yes
      exact h j (by omega) b
    exact ⟨Nat.le_refl _,by omega,by intro j a b; omega⟩

omit [Stack.Window] in
private theorem cursor_eq (s : Model) (len : s.regs.get 10 = .lit n)
    (ptr : s.regs.get 11 = .ptr p) (tag : s.regs.get 12 = .lit mark)
    (test : s.regs.get 13 = .lit 7) : cursor s.regs s.cells p n = s := by
  have f (r : Regs) (i : BitVec 5) (x : Value) (nz : i ≠ 0#5)
      (h : r.get i = x) : r.set i x = r := by
    rw [Regs.get,ite_eq_right nz] at h
    funext j
    by_cases eq : j = i
    · subst j
      simp [Regs.set,h]
    simp [Regs.set,eq]
  rw [cursor,f _ _ _ (by decide) len,f _ _ _ (by decide) ptr,
    f _ _ _ (by decide) tag,f _ _ _ (by decide) test]

def segment (mask : Mask) (d : Data) (pc : PAddr) (s : Model) : Option (Nat × Cut) :=
  if pc = restart then
    match s.regs.get 10,s.regs.get 11 with
    | .lit n,.ptr p =>
      if s.regs.get 12 = .lit mark ∧ s.regs.get 13 = .lit 7 ∧ n.toNat < 2^63 then
        let k := scan mask d s.cells p 0 (min (d.size / 4) ((n.toNat - 4) / 4))
        if k = 0 then none else
          some (2 * k,Cut.freeze restart (cursor (after s.regs k) s.cells (pos p k) (left n k)))
      else none
    | _,_ => none
  else none

/-- This optimization changes neither the guarded run nor the ordinary
one-block fallback, including at the first non-NOP token. -/
def rule (mask : Mask) (d : Data) : Segments.Rule mask d where
  apply := segment mask d
  sound := by
    intro pc s blocks q hit
    unfold segment at hit
    split at hit
    case isFalse => contradiction
    rename_i start
    subst pc
    split at hit
    case h_2 => contradiction
    rename_i n p len ptr
    split at hit
    case isFalse => contradiction
    rename_i checks
    obtain ⟨tag,test,top⟩ := checks
    dsimp only at hit
    split at hit
    case isTrue => contradiction
    rename_i nonzero
    cases hit
    let fuel := min (d.size / 4) ((n.toNat - 4) / 4)
    let k := scan mask d s.cells p 0 fuel
    obtain ⟨_,bound,ok⟩ := scan_ok (mask := mask) (d := d) (cs := s.cells) (p := p) 0 fuel
    have space : 4 * k + 4 ≤ n.toNat := by
      have := Nat.min_le_right (d.size / 4) ((n.toNat - 4) / 4)
      unfold k fuel at *
      omega
    have path := loop (mask := mask) (d := d) (cs := s.cells) (p := p) s.regs k
      (room space top) (fun i hi => ok i (by omega) hi)
    rw [cursor_eq s len ptr tag test] at path
    rw [Family.advance,Cut.thaw,show (Cut.freeze restart s).pc = restart from rfl,path]
    rfl

end M0.Runtime.Reloc.Family.Queries.Nop
