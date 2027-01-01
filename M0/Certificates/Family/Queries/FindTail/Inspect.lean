import M0.Certificates.Family.Queries.FindTail.Spec

/-! The loop distinguishes an immediate child from a NOP using four
byte loads. Only the former reaches the recursive call. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop

open private M0.Runtime.Reloc.Family.Queries.Nop.enter from M0.Certificates.Family.Queries.Nop

private def inspectCode := rv_sites% KA.snapshot [inspect,descend]

private theorem pointer {i : Site} {tail : List Site} {pc : PAddr}
    (base : r.get 9 = .lit cur) (pos : fetch d cs .ld (.lit (cur+0)) = some (.ptr p))
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load .ld 11 9 0 := by kernel_rfl) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set 11 (.ptr p),cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind,permits]; simp only [base]; rfl
  have step : act d i.pc (i.row.npc i.pc) ⟨r,cs⟩ i.act =
      some (i.row.npc i.pc,⟨r.set 11 (.ptr p),cs⟩) := by
    rw [kind,act,ite_eq_left (by decide),base]
    change (fetch d cs .ld (.lit (cur+0))).bind
      (fun v => some (i.row.npc i.pc,Model.mk (r.set 11 v) cs)) = _
    rw [pos]
    rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,step,Option.bind_some]

private def branch := rv_pc% KA.nodeFind [345]
private def branchCode := rv_sites% KA.snapshot [branch,descend]

private def decoded (r : Regs) (p v raw : PAddr) : Regs :=
  let a := ((((r.set 11 (.ptr p)).set 12 (.lit 0)).set 13 (.lit 0)).set 14 (.lit v)).set 15 (.lit 0)
  let b := ((a.set 12 (.lit 0)).set 13 (.lit 0)).set 14 (.lit raw)
  ((b.set 12 (.lit 0)).set 13 (.lit raw)).set 13 (.lit raw)

private theorem choose (r : Regs) {v : Nat} (kind : v = 1 ∨ v = 2 ∨ v = 4)
    (test : r.get 21 = .lit 0x01000000) :
    Family.sites mask d branch ⟨decoded r p (addr v) (addr (v*2^24)),cs⟩ branchCode =
      some (if v = 1 then descend else check,⟨decoded r p (addr v) (addr (v*2^24)),cs⟩) := by
  let t := decoded r p (addr v) (addr (v*2^24))
  have flag : t.get 21 = .lit 0x01000000 := test
  change (((Value.test .BNE (t.get 13) (t.get 21)).map
      (fun hit => (if hit then check else descend,t))).map
      (fun q => (q.1,Model.mk q.2 cs))).bind (fun q => some q) = _
  rw [flag]
  rcases kind with rfl|rfl|rfl <;> rfl

private theorem inspectAt (r : Regs) {v : Nat} (kind : v = 1 ∨ v = 2 ∨ v = 4)
    (base : r.get 9 = .lit cur) (pos : fetch d cs .ld (.lit (cur+0)) = some (.ptr p))
    (test : r.get 21 = .lit 0x01000000) (h : BytesAt mask d cs p (addr v)) :
    Family.step mask d inspect ⟨r,cs⟩ =
      some (if v = 1 then descend else check,⟨decoded r p (addr v) (addr (v*2^24)),cs⟩) := by
  change Family.sites mask d inspect ⟨r,cs⟩ inspectCode = _
  unfold inspectCode
  rw [pointer base pos,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 1 (.lit 0) h.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 13 2 (.lit 0) h.2.1,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 14 3 (.lit (addr v)) h.2.2.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 15 0 (.lit 0) h.2.2.2]
  have proof := choose (p := p) (cs := cs) (mask := mask) (d := d) r kind test
  rcases kind with rfl|rfl|rfl <;> exact proof

theorem immediate (src : Source d dt) (h : Input d s cur out j limit) (tag : Word dt mask j 1) :
    ∃ t, Family.step mask d inspect s = some (descend,t) ∧ t.cells = s.cells ∧
      ∀ i : BitVec 5, i.toNat < 11 ∨ 15 < i.toNat → t.regs.get i = s.regs.get i := by
  refine ⟨_,inspectAt s.regs (v := 1) (.inl rfl) h.ptr h.pos h.test
    (SkipTail.bytes src s.cells tag (.inl rfl)),rfl,?_⟩
  intro i outside
  simp only [decoded,Regs.get,Regs.set]
  simp only [ite_eq_right (show i ≠ 11 from by intro eq; subst i; revert outside; decide),ite_eq_right (show i ≠ 12 from by intro eq; subst i; revert outside; decide),
    ite_eq_right (show i ≠ 13 from by intro eq; subst i; revert outside; decide),ite_eq_right (show i ≠ 14 from by intro eq; subst i; revert outside; decide),
    ite_eq_right (show i ≠ 15 from by intro eq; subst i; revert outside; decide)]

private def savedRegs (r : Regs) (p : PAddr) : Regs :=
  (decoded r p 4 Nop.mark).set 12 (.lit Nop.mark)

private def startCode := rv_sites% KA.snapshot [first,Nop.readToken]

private theorem beginRun (r : Regs) (h : r.get 10 = .lit n) (bound : bcond .BGE 7 n = false) :
    let t := savedRegs r p
    Family.step mask d first ⟨t,cs⟩ = some (Nop.readToken,Nop.cursor t cs (p+4) n) := by
  let t := savedRegs r p
  let u := (t.set 11 (.ptr (p+4))).set 13 (.lit 7)
  have size : u.get 10 = .lit n := h
  have same : Nop.cursor u cs (p+4) n = ⟨u,cs⟩ :=
    M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq (Model.mk u cs) size rfl rfl rfl
  have eq : Nop.cursor u cs (p+4) n = Nop.cursor t cs (p+4) n := by
    have regEq : (Nop.cursor u cs (p+4) n).regs = (Nop.cursor t cs (p+4) n).regs := by
      funext a
      simp only [Nop.cursor,u,Regs.set]
      repeat' (split; · rfl)
      rfl
    exact congrArg (fun x => Model.mk x cs) regEq
  dsimp only
  rw [← eq,same]
  have branch : Family.step mask d first ⟨savedRegs r p,cs⟩ = Family.step mask d Nop.restart ⟨u,cs⟩ := by
    change Family.sites mask d first ⟨savedRegs r p,cs⟩ startCode = _
    unfold startCode
    rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4))]
    rfl
  rw [branch,← same]
  exact M0.Runtime.Reloc.Family.Queries.Nop.enter u bound

theorem start (src : Source d dt) (h : Input d s cur out j (limit-j))
    (tag : Word dt mask j 4) (room : j+8 ≤ limit) (signed : limit < 2^63) :
    ∃ t, Family.run mask d inspect s 3 =
        some (Nop.readToken,Nop.cursor t s.cells (addr (j+4)) (addr (limit-j))) ∧
      t.get 9 = .lit cur ∧ t.get 8 = .lit out ∧ t.get 2 = s.regs.get 2 := by
  have one := inspectAt (v := 4) s.regs (.inr (.inr rfl)) h.ptr h.pos h.test
    (SkipTail.bytes src s.cells tag (by decide))
  have two : Family.step mask d check ⟨decoded s.regs (addr j) 4 Nop.mark,s.cells⟩ =
      some (first,⟨savedRegs s.regs (addr j),s.cells⟩) := by kernel_rfl
  have three := beginRun (d := d) (mask := mask) (cs := s.cells) (p := addr j) s.regs h.length
    (SkipTail.enough (by omega) (by omega))
  rw [add4] at three
  refine ⟨savedRegs s.regs (addr j),?_,h.ptr,h.result,rfl⟩
  change Family.step mask d inspect s = some (check,⟨decoded s.regs (addr j) 4 Nop.mark,s.cells⟩) at one
  rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,Family.run,three,Option.bind_some,Family.run]

/-- A direct END_NODE takes the branch straight to the cursor update.
No NOP scanner or preliminary cursor write is executed. -/
theorem direct (src : Source d dt) (h : Input d s cur out j (limit-j))
    (tag : Word dt mask j 2) :
    ∃ t, Family.run mask d inspect s 2 = some (decrement,⟨t,s.cells⟩) ∧
      t.get 9 = .lit cur ∧ t.get 8 = .lit out ∧ t.get 2 = s.regs.get 2 ∧
      t.get 10 = .lit (addr (limit-j)) ∧ t.get 11 = .ptr (addr j) ∧ t.get 14 = .lit 0x02000000 := by
  have one := inspectAt (v := 2) s.regs (.inr (.inl rfl)) h.ptr h.pos h.test
    (SkipTail.bytes src s.cells tag (by decide))
  let r := decoded s.regs (addr j) 2 0x02000000
  let t := r.set 12 (.lit Nop.mark)
  have two : Family.step mask d check ⟨r,s.cells⟩ = some (decrement,⟨t,s.cells⟩) := by unfold t r; kernel_rfl
  refine ⟨t,?_,h.ptr,h.result,rfl,h.length,rfl,rfl⟩
  change Family.step mask d inspect s = some (check,⟨r,s.cells⟩) at one
  rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.FindTail
