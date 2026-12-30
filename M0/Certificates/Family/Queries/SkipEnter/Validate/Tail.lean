import M0.Certificates.Family.Queries.SkipEnter.Validate.Op

/-! The last partial chunk is the same bytewise signed scan already
used by the guarded query evaluator. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open ByteScan (Loop)

omit [Stack.Window] in
private theorem ascii {data : Bytes} {k n : Nat} (valid : ∀ u, u < n → (data (k+u)).toNat < 128) :
    ∃ x, ByteScan.search data Loop.tail.test k n = .miss x := by
  induction n generalizing k with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    have clean : Loop.tail.test (data k) = false := Ascii.nonnegative (valid 0 (Nat.succ_pos _))
    rw [ByteScan.search]
    dsimp only
    rw [clean,ite_eq_right (by decide)]
    by_cases z : n = 0
    · rw [ite_eq_left z];exact ⟨_,rfl⟩
    obtain ⟨x,rest⟩ := ih (k := k+1) (fun u hu => by
      rw [show k+1+u = k+(u+1) by omega];exact valid _ (by omega))
    rw [ite_eq_right z,rest]
    exact ⟨x,rfl⟩

private def setupCode := rv_sites% KA.snapshot [Ascii.setupPC,Ascii.tailPC]

private theorem start (h : Cursor r sp dst ra j size i) :
    ∃ u, Family.step mask d Ascii.setupPC ⟨r,cs⟩ =
      some (Loop.tail.start,Loop.tail.frame .tree ⟨u,cs⟩ (j + i) i size (u.get 25)) ∧
      Live u sp dst ra j size := by
  let b := r.set 18 (.lit (-addr i))
  let u := b.set 13 (.ptr (addr (j + i)))
  have same : Loop.tail.frame .tree ⟨u,cs⟩ (j + i) i size (u.get 25) = ⟨u,cs⟩ := by
    change Model.mk ((((u.set 16 (.lit (Node.Name.count size))).set 18
      (.lit (-addr i))).set 13 (.ptr (addr (j + i)))).set 25 (u.get 25)) cs = _
    rw [ByteScan.preserve (r := u) (by exact h.last),ByteScan.preserve (r := u) (by rfl),
      ByteScan.preserve (r := u) (by rfl),ByteScan.preserve (r := u) (by rfl)]
  have x : b.get 11 = .ptr (addr j) := h.ptr
  have y : b.get 13 = .lit (addr i) := h.pos
  refine ⟨u,?_,h.ra,h.stack,h.out,h.ptr,h.len⟩
  rw [same]
  change Family.sites mask d Ascii.setupPC ⟨r,cs⟩ setupCode = _
  unfold setupCode
  rw [writeReg 18 (.simple (.sub 18 0 13)) (.lit (-addr i)) (by
      intros;rw [Regs.core,Regs.simple,h.pos]
      have z : r.get 0 = .lit 0 := rfl
      rw [z,Value.sub,show (0:PAddr)-addr i = -addr i from BitVec.zero_sub _]),
    writeReg (r := b) 13 (.simple (.add 13 13 11)) (.ptr (addr (j + i))) (by
      intros;rw [Regs.core,Regs.simple,x,y,Value.add,BitVec.add_comm]
      simp only [addr,BitVec.ofNat_add])]
  rfl

theorem tail (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i < size) :
    ∃ n t, Family.run mask d Ascii.setupPC ⟨r,cs⟩ n = some (Ascii.resultPC,Model.mk t cs) ∧ Live t sp dst ra j size := by
  obtain ⟨u,pre,live⟩ := start (mask := mask) (d := d) (cs := cs) h
  have within := text.inside
  have small := text.small
  obtain ⟨x,miss⟩ := ascii (data := d.text) (k := j + i) (n := size - i) (fun k hk => by
    rw [Nat.add_assoc];exact text.ascii _ (by omega))
  have body := ByteScan.run (d := d) (h := mask) Loop.tail .tree ⟨u,cs⟩ (u.get 25)
    (j := j + i) (left := size - i) (used := i) (total := size) (by omega) (by omega)
    (by omega) small (by change _ ≤ d.size;omega) (by
      change ∀ k, _ → k < _ + (ByteScan.search d.text Loop.tail.test _ _).bytes _ → _
      rw [miss]
      intro k lo lt
      change k < j + i + (size - i) at lt
      have clear := text.free (k-j) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at clear
      exact decide_eq_true clear)
  dsimp only at body
  change Family.run mask d Loop.tail.start _ ((ByteScan.search d.text Loop.tail.test _ _).blocks _) =
    some (Loop.tail.finish .tree _ _ _ _ _ (ByteScan.search d.text Loop.tail.test _ _)) at body
  rw [miss] at body
  simp only [ByteScan.Result.blocks] at body
  let t := (Loop.tail.finish .tree ⟨u,cs⟩ (j + i) i size (size - i) (.miss x)).2.regs
  refine ⟨(2*(size - i)+1)+1,t,?_,live.ra,live.stack,live.out,live.ptr,live.len⟩
  rw [Family.run,pre,Option.bind_some,run_split]
  rw [body,Option.bind_some]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
