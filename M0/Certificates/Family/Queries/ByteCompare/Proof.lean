import M0.Certificates.Family.Queries.ByteCompare.Spec
import M0.Runtime.Allocation.Compare.Proof
import M0.Certificates.Family.Queries.ByteScan.Proof

/-! The two guarded byte reads and the counted loop have the same
return value and linked continuations as the concrete Compare contract.
Every scratch register and the unmodified stack remain observable. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteCompare
open MachCSL M0.Early Allocation.Processors ByteScan

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable [w : Stack.Window] {h : Mask} {d : Data}

private theorem head (s : Model) (p q : Input) (n : Nat) (ret : PAddr) :
    Family.step h d KA.memcmp (frame s p q n ret) =
      some (Compare.nextPC (Ascii.idx n),frame s p q n ret) := by
  have same : Family.step h d KA.memcmp (frame s p q n ret) =
      some (if Ascii.idx n == 0 then Compare.endPC else Compare.pc,
        frame s p q n ret) := by kernel_rfl
  rw [same]
  unfold Compare.nextPC
  by_cases z : Ascii.idx n = 0 <;> simp [z]

/-- A segment can begin at the function call or at a later comparison,
for example when a previous traversal ended inside the loop. -/
theorem enter {s : Model} {p q : Input} {n k : Nat} {pc ret : PAddr} {out : PAddr × Model}
    (entry : pc = KA.memcmp ∨ pc = Compare.nextPC (Ascii.idx n))
    (body : Family.run h d (Compare.nextPC (Ascii.idx n)) (frame s p q n ret) k = some out) :
    Family.run h d pc (frame s p q n ret) (count pc k) = some out := by
  rw [count]
  split
  · rename_i hit
    rw [beq_iff_eq.mp hit,Family.run,head,Option.bind_some]
    exact body
  rename_i miss
  rwa [entry.resolve_left (fun eq => miss (beq_iff_eq.mpr eq))]

private theorem returnsZero (s : Model) (p q : Input) (n : Nat) (ret : PAddr) :
    Family.step h d Compare.endPC (frame s p q n ret) =
      some (jumpPc (ret+0),answer (frame s p q n ret) 0) := by kernel_rfl

private theorem returnsDelta (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x y : BitVec 8) :
    Family.step h d Compare.diffPC (pair (frame s p q n ret) x y) =
      some (jumpPc (ret+0),answer (pair (frame s p q n ret) x y) (Compare.delta x y)) := by
  let t := pair (frame s p q n ret) x y
  let pc := rv_pc% KA.memcmp [11]
  have code : Family.step h d Compare.diffPC t =
      ((Regs.write pc t.regs 10 (some (.lit (Compare.delta x y)))).map fun r =>
        (r.1,Model.mk r.2 t.cells)).bind fun v =>
          Family.sites h d v.1 v.2 ((Blocks.memcmp_at10.sites.getD []).drop 1) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [code,Regs.write,ite_eq_left (by decide),Option.bind_some,Value.force_eq,
    Option.map_some,Option.bind_some]
  rfl

private theorem returnsEqual (s : Model) (p q : Input) (ret : PAddr) (x : BitVec 8) :
    Family.step h d Compare.endPC (pair (frame s p q 0 ret) x x) =
      some (jumpPc (ret+0),answer (pair (frame s p q 0 ret) x x) 0) := by kernel_rfl

private theorem bytes {p q : Input} (s : Model) (n : Nat) (ret : PAddr)
    (small : d.size < 2^64) (lp : p.pos < p.src.limit d) (lq : q.pos < q.src.limit d)
    (mp : p.src.valid h p.pos = true) (mq : q.src.valid h q.pos = true) :
    Family.step h d Compare.pc (frame s p q n ret) =
      some (if p.byte d ≠ q.byte d then Compare.diffPC else Compare.stepPC,
        pair (frame s p q n ret) (p.byte d) (q.byte d)) := by
  let a := BitVec.ofNat 64 p.pos + (0 : PAddr)
  let b := BitVec.ofNat 64 q.pos + (0 : PAddr)
  let t := frame s p q n ret
  let i := rv_pc% KA.memcmp [2]
  let j := rv_pc% KA.memcmp [3]
  let xs := Blocks.memcmp_at1.sites.getD []
  let x := Load.lbu.extend (p.byte d)
  let y := Load.lbu.extend (q.byte d)
  let u := Model.mk (t.regs.set 13 (.lit x)) t.cells
  obtain ⟨allowP,first⟩ := p.src.read .unsigned t p.pos mp lp small
  obtain ⟨allowQ,second⟩ := q.src.read .unsigned u q.pos mq lq small
  have left : Family.step h d Compare.pc t =
      if Compare.pc = Compare.pc ∧ p.src.allows h a = true then
        ((fetch d t.cells Decode.unsigned.op (p.src.address a)).bind fun v =>
          some (i,Model.mk (t.regs.set 13 v) t.cells)).bind fun r =>
            Family.sites h d r.1 r.2 (xs.drop 1)
      else none := by
    dsimp +zetaDelta only
    obtain ⟨src,_⟩ := p
    cases src <;> kernel_rfl
  have right : Family.sites h d i u (xs.drop 1) =
      if i = i ∧ q.src.allows h b = true then
        ((fetch d u.cells Decode.unsigned.op (q.src.address b)).bind fun v =>
          some (j,Model.mk (u.regs.set 14 v) u.cells)).bind fun r =>
            Family.sites h d r.1 r.2 (xs.drop 2)
      else none := by
    dsimp +zetaDelta only
    obtain ⟨src,_⟩ := q
    cases src <;> kernel_rfl
  have branch : Family.sites h d j (pair t (p.byte d) (q.byte d)) (xs.drop 2) =
      some (if x != y then Compare.diffPC else Compare.stepPC,pair t (p.byte d) (q.byte d)) := by
    dsimp +zetaDelta only
    kernel_rfl
  have eq : (x != y) = true ↔ p.byte d ≠ q.byte d := by
    rw [bne_iff_ne]
    constructor
    · intro neq hxy
      exact neq (congrArg Load.lbu.extend hxy)
    intro neq hit
    apply Compare.delta_nonzero neq
    change Compare.narrowed (x-y) = 0
    rw [hit,BitVec.sub_self]
    rfl
  rw [left,ite_eq_left ⟨rfl,allowP⟩,first,Option.bind_some,Option.bind_some]
  change Family.sites h d i u (xs.drop 1) = _
  rw [right,ite_eq_left ⟨rfl,allowQ⟩,second,Option.bind_some,Option.bind_some]
  change Family.sites h d j (pair t (p.byte d) (q.byte d)) (xs.drop 2) = _
  rw [branch]
  simp only [eq,t]

open Property

private def changes (p q : Input) (n : Nat) : List Effect :=
  [.core 12 (.lit (Ascii.idx (n+1) + (-1))),
   .core 11 (q.src.address (BitVec.ofNat 64 q.pos + 1)),
   .core 10 (p.src.address (BitVec.ofNat 64 p.pos + 1))]

private theorem changed (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x : BitVec 8) :
    output (pair (frame s p q (n+1) ret) x x) (changes p q n) =
      pair (frame s (p.atOffset 1) (q.atOffset 1) n ret) x x := by
  have decr : Ascii.idx (n+1) + (-1) = Ascii.idx n := by
    rw [Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have inc (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j+1) := by
    rw [BitVec.ofNat_add]; rfl
  simp only [changes,output,List.foldl_cons,List.foldl_nil,Effect.out,pair,frame,Input.addr,
    Input.atOffset,decr,inc]
  congr 1
  funext i
  by_cases a : i = 10
  · subst i; rfl
  by_cases b : i = 11
  · subst i; rfl
  by_cases c : i = 12
  · subst i; rfl
  simp only [Regs.set,ite_eq_right a,ite_eq_right b,ite_eq_right c]

private theorem atStep (s : Model) :
    Family.step h d Compare.stepPC s =
      Family.sites h d Compare.stepPC s (Blocks.memcmp_at4.sites.getD []) := by kernel_rfl

private theorem advancePair (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x : BitVec 8) :
    Family.step h d Compare.stepPC (pair (frame s p q (n+1) ret) x x) =
      some (Compare.nextPC (Ascii.idx n),pair (frame s (p.atOffset 1) (q.atOffset 1) n ret) x x) := by
  let xs := Blocks.memcmp_at4.sites.getD []
  let pc := rv_pc% KA.memcmp [7]
  let t := pair (frame s p q (n+1) ret) x x
  let u := pair (frame s (p.atOffset 1) (q.atOffset 1) n ret) x x
  have code : Family.step h d Compare.stepPC t = Family.sites h d Compare.stepPC t xs := atStep _
  have update : Family.sites h d Compare.stepPC t (xs.take 3) =
      some (pc,output t (changes p q n)) := by
    apply observed (es := changes p q n)
    · dsimp +zetaDelta only
      obtain ⟨a,_⟩ := p
      obtain ⟨b,_⟩ := q
      cases a <;> cases b <;> kernel_rfl
    · rfl
  have jump : Family.sites h d pc u (xs.drop 3) =
      some (Compare.nextPC (Ascii.idx n),u) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [code,← List.take_append_drop 3 xs,appendSites,update,Option.bind_some]
  change Family.sites h d pc (output t (changes p q n)) (xs.drop 3) = _
  rw [show output t (changes p q n) = u from changed _ _ _ _ _ _]
  exact jump

omit w in
private theorem pair_frame (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x : BitVec 8) :
    pair (frame s p q n ret) x x = frame (pair s x x) p q n ret := by
  simp only [pair,frame]
  congr 1
  funext i
  by_cases a : i = 13
  · subst i; rfl
  by_cases b : i = 14
  · subst i; rfl
  simp only [Regs.set,ite_eq_right a,ite_eq_right b]

omit w in
private theorem overwrite (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x u v : BitVec 8) :
    pair (frame (pair s x x) p q n ret) u v = pair (frame s p q n ret) u v := by
  rw [← pair_frame]
  simp only [pair]
  congr 1
  funext i
  by_cases a : i = 13
  · subst i; rfl
  by_cases b : i = 14
  · subst i; rfl
  simp only [Regs.set,ite_eq_right a,ite_eq_right b]

omit w in
private theorem finish_bump (s : Model) (p q : Input) (n : Nat) (ret : PAddr) (x : BitVec 8)
    (nz : n ≠ 0) (ans : Result) :
    finish s p q (n+1) ret ans.bump =
      finish (pair s x x) (p.atOffset 1) (q.atOffset 1) n ret ans := by
  have atNext (f : Input) (j : Nat) : (f.atOffset 1).atOffset j = f.atOffset (j+1) := by
    simp [Input.atOffset,Nat.add_assoc,Nat.add_comm 1]
  cases ans <;> simp only [Result.bump,finish,Nat.succ_ne_zero,ite_false,ite_eq_right nz,
    atNext,Nat.succ_sub_succ_eq_sub,overwrite]

/-- A mask may cover bytes after the first difference. The last
pair and both pointers are part of the postcondition. -/
theorem run (s : Model) (p q : Input) (ret : PAddr) {n : Nat}
    (width : n < 2^64) (small : d.size < 2^64)
    (lp : p.pos + n ≤ p.src.limit d) (lq : q.pos + n ≤ q.src.limit d)
    (mp : ∀ k, p.pos ≤ k → k < p.pos + (search d p q n).bytes n → p.src.valid h k = true)
    (mq : ∀ k, q.pos ≤ k → k < q.pos + (search d p q n).bytes n → q.src.valid h k = true) :
    let ans := search d p q n
    Family.run h d (Compare.nextPC (Ascii.idx n)) (frame s p q n ret) (ans.blocks n) =
      some (jumpPc (ret+0),finish s p q n ret ans) := by
  induction n generalizing s p q with
  | zero =>
    change Family.run h d Compare.endPC (frame s p q 0 ret) 1 = _
    rw [Family.run,returnsZero,Option.bind_some]
    rfl
  | succ n ih =>
    dsimp only
    rw [Compare.nextPC,ite_eq_left (bne_iff_ne.mpr (Compare.positive width))]
    have read : 0 < (search d p q (n+1)).bytes (n+1) := by
      cases search d p q (n+1) <;> simp [Result.bytes]
    have one := bytes (h := h) (d := d) (p := p) (q := q) s (n+1) ret small
      (by omega) (by omega) (mp p.pos (by omega) (by omega)) (mq q.pos (by omega) (by omega))
    rw [search] at mp mq ⊢
    dsimp only at mp mq ⊢
    by_cases eq : p.byte d ≠ q.byte d
    · rw [ite_eq_left eq] at one ⊢
      change Family.run h d _ _ 2 = _
      rw [Family.run,one,Option.bind_some,Family.run,returnsDelta,Option.bind_some]
      rfl
    rw [ite_eq_right eq] at one mp mq ⊢
    rw [← (show p.byte d = q.byte d from Classical.byContradiction eq)] at one
    by_cases zero : n = 0
    · subst n
      rw [ite_eq_left rfl]
      change Family.run h d _ _ 3 = _
      rw [Family.run,one,Option.bind_some,Family.run,advancePair,Option.bind_some]
      change Family.run h d Compare.endPC _ 1 = _
      rw [Family.run,returnsEqual,Option.bind_some]
      rfl
    rw [ite_eq_right zero] at mp mq ⊢
    let rest := search d (p.atOffset 1) (q.atOffset 1) n
    have readRest : rest.bump.bytes (n+1) = rest.bytes n + 1 := by
      cases rest <;> rfl
    have lenRest : rest.bump.blocks (n+1) = rest.blocks n + 1 + 1 := by
      cases rest <;> simp only [Result.bump,Result.blocks] <;> omega
    rw [readRest] at mp mq
    rw [lenRest,finish_bump _ _ _ _ _ (p.byte d) zero,Family.run,one,Option.bind_some,
      Family.run,advancePair,Option.bind_some,pair_frame]
    refine ih _ _ _ (by omega) (by dsimp [Input.atOffset]; omega)
      (by dsimp [Input.atOffset]; omega) ?_ ?_
    · intro k a b
      change p.pos+1 ≤ k at a
      change k < p.pos+1+rest.bytes n at b
      exact mp k (by omega) (by omega)
    intro k a b
    change q.pos+1 ≤ k at a
    change k < q.pos+1+rest.bytes n at b
    exact mq k (by omega) (by omega)

end M0.Runtime.Reloc.Family.Queries.ByteCompare
