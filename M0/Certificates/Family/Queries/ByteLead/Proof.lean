import M0.Certificates.Family.Queries.ByteLead.Spec
import M0.Certificates.Family.Queries.ByteScan.Proof

/-! The alignment loop shares the guarded signed load with the tail
scan. Only the prefix examined through the first exit is constrained. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteLead
open MachCSL M0.Early ByteScan Property

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

variable [w : Stack.Window] {h : Mask} {d : Data}

omit w in
private theorem set_tmp (p : Slice) (s : Model) (i : Nat) (x y : Value) :
    Model.mk ((p.frame s i x).regs.set 18 y) s.cells = p.frame s i y := by
  simp only [Slice.frame]
  apply congrArg (fun r => Model.mk r s.cells)
  funext j
  by_cases hit : j = 18 <;> simp only [Regs.set,hit,ite_true,ite_false]

private theorem locate (p : Slice) (s : Model) (i : Nat) (tmp : Value) :
    Family.step h d Ascii.leadPC (p.frame s i tmp) =
      Family.sites h d (rv_pc% KA.fromUtf8 [44])
        (p.frame s i (p.src.address (Ascii.idx (p.addr + i)))) ((Blocks.fromUtf8_at43.sites.getD []).drop 1) := by
  let t := p.frame s i tmp
  let addr := Ascii.idx p.addr + Ascii.idx i
  let es := [Effect.core 18 (p.src.address addr)]
  let xs := Blocks.fromUtf8_at43.sites.getD []
  have code (u : Model) : Family.step h d Ascii.leadPC u =
      Family.sites h d Ascii.leadPC u xs := by dsimp +zetaDelta only; kernel_rfl
  have add : Family.sites h d Ascii.leadPC t (xs.take 1) =
      some (rv_pc% KA.fromUtf8 [44],output t es) := by
    apply observed (es := es)
    · dsimp +zetaDelta only
      obtain ⟨src,_,_,_⟩ := p
      cases src <;> kernel_rfl
    · rfl
  have out : output t es = p.frame s i (p.src.address (Ascii.idx (p.addr + i))) := by
    rw [Ascii.idx,BitVec.ofNat_add]
    exact set_tmp _ _ _ _ _
  rw [code,← List.take_append_drop 1 xs,appendSites,add,Option.bind_some,out]

private theorem probe (p : Slice) (s : Model) (i : Nat) (tmp : Value)
    (mask : p.src.valid h (p.addr + i) = true) (room : p.addr + i < p.src.limit d) (small : d.size < 2^64) :
    let x := Decode.signed.word (p.src.text d (p.addr + i))
    Family.step h d Ascii.leadPC (p.frame s i tmp) =
      some (if x.slt 0 then nonAscii else Ascii.checkPC, p.frame s i (.lit x)) := by
  dsimp only
  let a := BitVec.ofNat 64 (p.addr + i) + (0 : PAddr)
  let t := p.frame s i (p.src.address (Ascii.idx (p.addr + i)))
  let j := rv_pc% KA.fromUtf8 [44]
  let k := rv_pc% KA.fromUtf8 [45]
  let xs := Blocks.fromUtf8_at43.sites.getD []
  let x := Decode.signed.word (p.src.text d (p.addr + i))
  obtain ⟨allow,read⟩ := p.src.read .signed t (p.addr + i) mask room small
  have get : Family.sites h d j t (xs.drop 1) =
      if j = j ∧ p.src.allows h a = true then
        ((fetch d t.cells Decode.signed.op (p.src.address a)).bind fun v =>
          some (k,Model.mk (t.regs.set 18 v) t.cells)).bind fun r =>
            Family.sites h d r.1 r.2 (xs.drop 2)
      else none := by
    dsimp +zetaDelta only
    obtain ⟨src,_,_,_⟩ := p
    cases src <;> kernel_rfl
  have branch : Family.sites h d k (p.frame s i (.lit x)) (xs.drop 2) =
      some (if x.slt 0 then nonAscii else Ascii.checkPC,p.frame s i (.lit x)) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [locate]
  change Family.sites h d j t (xs.drop 1) = _
  rw [get,ite_eq_left ⟨rfl,allow⟩,read,Option.bind_some,Option.bind_some]
  change Family.sites h d k ⟨t.regs.set 18 (.lit x),s.cells⟩ (xs.drop 2) = _
  rw [show Model.mk (t.regs.set 18 (.lit x)) s.cells = p.frame s i (.lit x) from set_tmp _ _ _ _ _]
  exact branch

private theorem alignment (p : Slice) (s : Model) (i : Nat) (tmp : Value) :
    Family.step h d Ascii.checkPC (p.frame s i tmp) =
      some (if p.low i == 0 then Ascii.choosePC else Ascii.skipPC,
        p.frame s i (.lit (p.low i))) := by
  let t := p.frame s i tmp
  let pc := rv_pc% KA.fromUtf8 [48]
  let xs := Blocks.fromUtf8_at46.sites.getD []
  let es := [Effect.core 18 (.lit (p.delta - Ascii.idx i)),Effect.core 18 (.lit (p.low i))]
  have code (u : Model) : Family.step h d Ascii.checkPC u =
      Family.sites h d Ascii.checkPC u xs := by dsimp +zetaDelta only; kernel_rfl
  have update : Family.sites h d Ascii.checkPC t (xs.take 2) =
      some (pc,output t es) := by
    apply observed (es := es)
    · dsimp +zetaDelta only
      kernel_rfl
    · rfl
  have final : output t es = p.frame s i (.lit (p.low i)) := by
    change Model.mk ((t.regs.set 18 (.lit (p.delta - Ascii.idx i))).set 18 (.lit (p.low i))) s.cells = _
    simp only [t,Slice.frame]
    apply congrArg (fun r => Model.mk r s.cells)
    funext j
    by_cases hit : j = 18 <;> simp only [Regs.set,hit,ite_true,ite_false]
  have jump : Family.sites h d pc (p.frame s i (.lit (p.low i))) (xs.drop 2) =
      some (if p.low i != 0 then Ascii.skipPC else Ascii.choosePC,
        p.frame s i (.lit (p.low i))) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [code,← List.take_append_drop 2 xs,appendSites,update,Option.bind_some]
  change Family.sites h d pc (output t es) (xs.drop 2) = _
  rw [final,jump]
  by_cases eq : p.low i = 0 <;> simp [eq]

private theorem advance (p : Slice) (s : Model) (i : Nat) (tmp : Value)
    (room : i < p.size) (width : p.size < 2^64) :
    Family.step h d Ascii.skipPC (p.frame s i tmp) =
      some (if i+1 < p.size then Ascii.leadPC else Ascii.resultPC,p.frame s (i+1) tmp) := by
  let t := p.frame s i tmp
  let pc := rv_pc% KA.fromUtf8 [42]
  let xs := Blocks.fromUtf8_at41.sites.getD []
  let es := [Effect.core 13 (.lit (Ascii.idx i + 1))]
  have code (u : Model) : Family.step h d Ascii.skipPC u =
      Family.sites h d Ascii.skipPC u xs := by dsimp +zetaDelta only; kernel_rfl
  have inc : Family.sites h d Ascii.skipPC t (xs.take 1) =
      some (pc,output t es) := by
    apply observed (es := es)
    · dsimp +zetaDelta only
      kernel_rfl
    · rfl
  have out : output t es = p.frame s (i+1) tmp := by
    simp only [es,output,List.foldl_cons,List.foldl_nil,Effect.out,t,Slice.frame,Ascii.idx_succ]
    apply congrArg (fun r => Model.mk r s.cells)
    funext j
    by_cases hit : j = 13
    · subst j; rfl
    simp only [Regs.set,ite_eq_right hit]
  have jump : Family.sites h d pc (p.frame s (i+1) tmp) (xs.drop 1) =
      some (if !(Ascii.idx (i+1)).ult (Ascii.idx p.size) then Ascii.resultPC else Ascii.leadPC,
        p.frame s (i+1) tmp) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [code,← List.take_append_drop 1 xs,appendSites,inc,Option.bind_some]
  change Family.sites h d pc (output t es) (xs.drop 1) = _
  rw [out,jump,Ascii.ult (by omega) width]
  by_cases more : i+1 < p.size <;> simp [more]

omit w in
private theorem observedPos (p : Slice) (i n : Nat) :
    i ≤ (search d p i n).last := by
  induction n generalizing i with
  | zero => exact (Nat.le_refl _)
  | succ n ih =>
    rw [search]
    dsimp only
    split
    · exact (Nat.le_refl _)
    split
    · exact (Nat.le_refl _)
    split
    · exact (Nat.le_refl _)
    exact Nat.le_trans (Nat.le_succ i) (ih _)

/-- An arbitrary live prefix, including a partial index from a
previous cut. The machine reads no byte past the stopping position. -/
theorem run (p : Slice) (s : Model) (i : Nat) (tmp : Value) {n : Nat}
    (len : i+n = p.size) (pos : 0 < n) (width : p.size < 2^64)
    (small : d.size < 2^64) (limit : p.addr + p.size ≤ p.src.limit d)
    (mask : ∀ k, p.addr + i ≤ k → k ≤ p.addr + (search d p i n).last → p.src.valid h k = true) :
    let ans := search d p i n
    Family.run h d Ascii.leadPC (p.frame s i tmp) ans.blocks =
      some (ans.pc,ans.finish p s) := by
  induction n generalizing i tmp with
  | zero => omega
  | succ n ih =>
    dsimp only
    let x := Decode.signed.word (p.src.text d (p.addr + i))
    have first := mask (p.addr + i) (Nat.le_refl _) (Nat.add_le_add_left (observedPos _ _ _) _)
    have a := probe p s i tmp first (by omega) small
    dsimp only at a
    rw [search] at mask ⊢
    dsimp only at mask ⊢
    by_cases bad : x.slt 0 = true
    · rw [ite_eq_left bad] at a ⊢
      change Family.run h d _ _ 1 = _
      rw [Family.run,a,Option.bind_some]
      rfl
    rw [ite_eq_right bad] at a mask ⊢
    have b := alignment (h := h) (d := d) p s i (.lit x)
    by_cases aligned : (p.low i == 0) = true
    · rw [ite_eq_left aligned] at b ⊢
      change Family.run h d _ _ 2 = _
      rw [Family.run,a,Option.bind_some,Family.run,b,Option.bind_some]
      rfl
    rw [ite_eq_right aligned] at b mask ⊢
    have c := advance (h := h) (d := d) p s i (.lit (p.low i)) (by omega) width
    by_cases zero : n = 0
    · rw [ite_eq_left zero]
      rw [ite_eq_right (by omega)] at c
      change Family.run h d _ _ 3 = _
      rw [Family.run,a,Option.bind_some,Family.run,b,Option.bind_some,Family.run,c,Option.bind_some]
      rfl
    rw [ite_eq_right zero] at mask ⊢
    rw [ite_eq_left (by omega)] at c
    change Family.run h d _ _ ((search d p (i+1) n).blocks+3) = _
    rw [Family.run,a,Option.bind_some,Family.run,b,Option.bind_some,Family.run,c,Option.bind_some]
    exact ih _ _ (by omega) (by omega) (fun k lo hi => mask k (by omega) hi)

end M0.Runtime.Reloc.Family.Queries.ByteLead
