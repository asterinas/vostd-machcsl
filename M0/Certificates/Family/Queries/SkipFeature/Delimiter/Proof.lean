import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Spec

/-! Check both basic blocks from the linked init copy, then induct over
the prefix ending at the first hit or the exhausted remainder. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped ByteScan Property

set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

variable [w : Stack.Window] {h : Mask} {d : Data}
  {s : Model} {j used total left : Nat} {key : PAddr}

private def branchPC := rv_pc% KA.isaNext [41]
private def backPC := rv_pc% KA.isaNext [44]
private def branches := rv_sites% KA.initSnapshot [branchPC,nextPC]
private def increments := rv_sites% KA.initSnapshot [nextPC,backPC]
private def again := rv_sites% KA.initSnapshot [backPC,missPC]

private theorem read (key : PAddr) (src : Storage) (s : Model)
    (j used total : Nat) (last : Value) (mask : src.valid h j = true)
    (room : j < src.limit d) (small : d.size < 2^64) :
    let l := Loop.split key
    Family.step h d start (l.frame src s j used total last) =
      some (if l.test (src.text d j) = true then hitPC else nextPC,
        l.frame src s j used total (.lit (l.decode.word (src.text d j)))) := by
  dsimp only
  let l := Loop.split key
  let a := BitVec.ofNat 64 j + (0 : PAddr)
  obtain ⟨allow,fetchByte⟩ := src.read (d := d) l.decode s j mask room small
  let r := l.frame src s j used total last
  have eq : Family.step h d start r =
      if start = start ∧ src.allows h a = true then
        ((fetch d s.cells l.decode.op (src.address a)).bind fun x =>
          some (branchPC,Model.mk (r.regs.set l.dst x) s.cells)).bind fun q =>
            Family.sites h d q.1 q.2 branches
      else none := by
    cases src <;> dsimp +zetaDelta only <;> kernel_rfl
  rw [eq,ite_eq_left ⟨rfl,allow⟩,fetchByte,Option.bind_some,Option.bind_some]
  have branch : Family.sites h d branchPC
      ⟨r.regs.set l.dst (.lit (l.decode.word (src.text d j))),s.cells⟩ branches =
      some (if l.test (src.text d j) then hitPC else nextPC,
        Model.mk (r.regs.set l.dst (.lit (l.decode.word (src.text d j)))) s.cells) := by
    cases src <;> dsimp +zetaDelta only <;> kernel_rfl
  rw [branch]
  congr 3
  funext x
  by_cases hit : x = 13#5 <;> simp [r,Loop.frame,Regs.set,hit,l,Loop.dst]

open private M0.Runtime.Reloc.Family.Queries.ByteScan.effects
  M0.Runtime.Reloc.Family.Queries.ByteScan.more
  M0.Runtime.Reloc.Family.Queries.ByteScan.changed
  M0.Runtime.Reloc.Family.Queries.ByteScan.more_iff from M0.Certificates.Family.Queries.ByteScan.Proof

private theorem tick (key : PAddr) (src : Storage) (s : Model) (j used total : Nat)
    (last : Value) (room : used+1 ≤ total) (small : total < 2^64) :
    let l := Loop.split key
    Family.step h d nextPC (l.frame src s j used total last) =
      some (if used+1 < total then start else missPC,
        l.frame src s (j+1) (used+1) total last) := by
  let l := Loop.split key
  let u := l.frame src s j used total last
  dsimp only
  have code : Family.step h d nextPC u = Family.sites h d nextPC u (increments ++ again) := by kernel_rfl
  have add : Family.sites h d nextPC u increments =
      some (backPC,output u (M0.Runtime.Reloc.Family.Queries.ByteScan.effects l src j used total)) := by
    apply observed (es := M0.Runtime.Reloc.Family.Queries.ByteScan.effects l src j used total)
    · cases src <;> dsimp +zetaDelta only <;> kernel_rfl
    · rfl
  let v := l.frame src s (j+1) (used+1) total last
  have branch : Family.sites h d backPC v again =
      some (if M0.Runtime.Reloc.Family.Queries.ByteScan.more l used total then start else missPC,v) := by
    dsimp +zetaDelta only
    kernel_rfl
  rw [code,appendSites,add,Option.bind_some]
  unfold u
  rw [M0.Runtime.Reloc.Family.Queries.ByteScan.changed]
  change Family.sites h d backPC v again = _
  rw [branch]
  simp only [M0.Runtime.Reloc.Family.Queries.ByteScan.more_iff l room small]
  rfl

theorem run {q : ByteScan.Result} (key : PAddr) (src : Storage) (s : Model) (last : Value)
    (first : First key (src.text d) j left q)
    (limit : used + left = total) (width : total < 2^64) (small : d.size < 2^64)
    (within : j + left ≤ src.limit d)
    (mask : ∀ k, j ≤ k → k < j + q.bytes left → src.valid h k = true) :
    Family.run h d start ((Loop.split key).frame src s j used total last) (q.blocks left) =
      some (finish key src s j used total left q) := by
  induction first generalizing used last with
  | @found j n hit =>
    have atJ := read key src s j used total last
      (mask j (Nat.le_refl _) (by simp [ByteScan.Result.bytes])) (by omega) small
    dsimp only at atJ
    rw [ite_eq_left hit] at atJ
    change Family.run h d _ _ 1 = _
    rw [Family.run,atJ,Option.bind_some]
    rfl
  | @last j miss =>
    have atJ := read key src s j used total last
      (mask j (Nat.le_refl _) (by simp [ByteScan.Result.bytes])) (by omega) small
    dsimp only at atJ
    rw [ite_eq_right (by simp [miss])] at atJ
    have advance := tick (h:=h) (d:=d) key src s j used total
      (.lit ((Loop.split key).decode.word (src.text d j))) (by omega) width
    dsimp only at advance
    rw [ite_eq_right (by omega)] at advance
    change Family.run h d _ _ 2 = _
    rw [Family.run,atJ,Option.bind_some,Family.run,advance,Option.bind_some]
    rfl
  | @skip j n r miss tail ih =>
    have pos := tail.nonempty
    have bytes : r.bump.bytes (n+1) = r.bytes n + 1 := by cases r <;> rfl
    have blocks : r.bump.blocks (n+1) = r.blocks n + 1 + 1 := by
      cases r <;> simp only [ByteScan.Result.bump,ByteScan.Result.blocks] <;> omega
    have out : finish key src s j used total (n+1) r.bump =
        finish key src s (j+1) (used+1) total n r := by
      cases r <;> simp [finish,ByteScan.Result.bump,Loop.finish,exitPC,Nat.add_left_comm,Nat.add_comm]
    rw [bytes] at mask
    have atJ := read key src s j used total last
      (mask j (Nat.le_refl _) (by omega)) (by omega) small
    dsimp only at atJ
    rw [ite_eq_right (by simp [miss])] at atJ
    have advance := tick (h:=h) (d:=d) key src s j used total
      (.lit ((Loop.split key).decode.word (src.text d j))) (by omega) width
    dsimp only at advance
    rw [ite_eq_left (by omega)] at advance
    rw [blocks,out,Family.run,atJ,Option.bind_some,Family.run,advance,Option.bind_some]
    exact ih _ (by omega) (by omega) (fun k a b => mask k (by omega) (by omega))

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
