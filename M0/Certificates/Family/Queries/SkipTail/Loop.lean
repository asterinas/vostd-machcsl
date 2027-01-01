import M0.Certificates.Family.Queries.SkipTail.Scan

/-! No trace or iteration count is supplied. Induct on the shape of the
DTB tail. The signed length branch must permit each following token. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

variable {limit stop : Nat} {kind : Next}

omit [Stack.Window] in
theorem Tail.ends (h : Tail dt mask j stop kind) :
    j ≤ stop ∧ Word dt mask stop kind.tag := by
  induction h with
  | last h => exact ⟨Nat.le_refl _,h⟩
  | pad _ _ ih => exact ⟨by omega,ih.2⟩

omit [Stack.Window] in
theorem enough (low : 8 ≤ len) (signed : len < 2^63) : bcond .BGE 7 (addr len) = false := by
  have length : (addr len).toNat = len := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have test := Nop.room (k := 1) (n := addr len) (by omega) (by omega) 0 (by decide)
  simpa [Nop.left] using test

omit [Stack.Window] in
theorem add4 (j : Nat) : addr j + 4 = addr (j+4) := by
  rw [addr,addr,BitVec.ofNat_add]
  rfl

omit [Stack.Window] in
theorem cancel4 (j : Nat) : addr (j+4) + (-4) = addr j := by
  rw [← add4,BitVec.add_assoc,show (4 : PAddr)+(-4) = 0 by decide]
  exact BitVec.add_zero _

theorem Tail.run (h : Tail dt mask j stop kind) (src : Source d dt)
    (room : stop+4 ≤ limit) (signed : limit < 2^63) (r : Regs) (cs : Cells) :
    ∃ u, Family.run mask d scan (Nop.cursor r cs (addr j) (addr (limit-j+4)))
      (2*((stop-j)/4)+1) = some (save,Nop.cursor u cs (addr stop+4) (addr (limit-stop))) ∧
      Kept r u := by
  induction h generalizing r with
  | @last j kind token =>
    have body := consume (n := addr (limit-j+4)) r
      (show kind.tag = 1 ∨ kind.tag = 2 ∨ kind.tag = 4 by cases kind <;> decide)
      (bytes src cs token (by cases kind <;> decide))
    obtain ⟨u,step,kept⟩ := body
    rw [ite_eq_right (show kind.tag ≠ 4 by cases kind <;> decide),cancel4] at step
    refine ⟨u,?_,kept⟩
    rw [Nat.sub_self]
    change Family.run _ _ _ _ 1 = _
    rw [Family.run,step,Option.bind_some,Family.run]
  | @pad j stop kind token tail ih =>
    have le := tail.ends.1
    obtain ⟨u,step,keep⟩ := consume (n := addr (limit-j+4)) r (Or.inr (Or.inr rfl))
      (bytes src cs token (by decide))
    rw [ite_eq_left rfl,cancel4,add4] at step
    obtain ⟨v,run,kept⟩ := ih room u
    rw [show limit-(j+4)+4 = limit-j by omega] at run
    refine ⟨v,?_,kept.1.trans keep.1,kept.2.1.trans keep.2.1,keep.2.2.trans kept.2.2⟩
    have ready := enough (len := limit-j) (by omega) (by omega)
    rw [show 2*((stop-j)/4)+1 = (2*((stop-(j+4))/4)+1)+1+1 by omega,
      Family.run,step,Option.bind_some,Family.run,repeatTest u ready,Option.bind_some]
    exact run

end M0.Runtime.Reloc.Family.Queries.SkipTail
