import M0.Certificates.Family.Queries.SkipTail.Close
import M0.Certificates.Family.Queries.SkipTail.Loop

/-! The first padding token has already been observed in a0/a1/a3's
live slice. From skip_current_node[141], execute the guard, the
structural loop and both cursor commits. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop
variable {limit stop : Nat} {kind : Next}

private def initial (r : Regs) (cs : Cells) (p n : PAddr) : Model :=
  ⟨((r.set 10 (.lit n)).set 11 (.ptr p)).set 13 (.lit Nop.mark),cs⟩

private theorem beginRun (r : Regs) (cs : Cells) (guard : bcond .BGE 7 n = false) :
    ∃ u, Family.run mask d check (initial r cs p n) 2 =
      some (scan,Nop.cursor u cs (p+4) n) ∧ Kept r u := by
  let a := (initial r cs p n).regs.set 12 (.lit Nop.mark)
  let u := (a.set 11 (.ptr (p+4))).set 13 (.lit 7)
  have eq : Nop.cursor u cs (p+4) n = ⟨u,cs⟩ :=
    M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq (Model.mk u cs) rfl rfl rfl rfl
  refine ⟨u,?_,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have firstBranch : Family.step mask d check (initial r cs p n) =
      some (first,⟨a,cs⟩) := by rfl
  have secondBranch : Family.step mask d first ⟨a,cs⟩ = some (scan,⟨u,cs⟩) := by
    let testCode := rv_sites% Blocks.extraSnapshot [first,scan]
    change Family.sites mask d first ⟨a,cs⟩ testCode = _
    unfold testCode
    rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4)) rfl]
    change some ((if bcond .BGE 7 n then again+270 else scan),Model.mk u cs) = _
    rw [guard]
    rfl
  rw [eq,Family.run,firstBranch,Option.bind_some,Family.run,secondBranch,Option.bind_some,Family.run]

private theorem enter (h : Input s sp cur j len) (guard : bcond .BGE 7 (addr len) = false) :
    ∃ u, Family.run mask d check s 2 =
      some (scan,Nop.cursor u s.cells (addr (j+4)) (addr len)) ∧ Kept s.regs u := by
  have eq (r : Regs) (i : BitVec 5) (v : Value) (nz : i ≠ 0#5)
      (held : r.get i = v) : r.set i v = r := by
    rw [Regs.get,ite_eq_right nz] at held
    funext z
    by_cases hit : z = i
    · subst z
      simp [Regs.set,held]
    simp [Regs.set,hit]
  have init : initial s.regs s.cells (addr j) (addr len) = s := by
    rw [initial,eq _ _ _ (by decide) h.left,eq _ _ _ (by decide) h.ptr,eq _ _ _ (by decide) h.nop]
  have run := beginRun (mask := mask) (d := d) (p := addr j) s.regs s.cells guard
  rw [init,add4] at run
  exact run

/-- The total number of blocks is obtained from the first non-padding
offset. Both successful and diagnostic paths consume the closing word. -/
theorem padded (src : Source d dt) (frame : Frame d sp cur)
    (h : Input s sp cur j (limit-j)) (tail : Tail dt mask (j+4) stop kind)
    (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ t, Family.run mask d check s (2*((stop-(j+4))/4)+5) = some (kind.pc,t) ∧
      Result t sp cur stop (limit-stop-4) kind ∧
      High s.regs t.regs ∧ t.cells = written (saved s.cells cur (addr stop) (addr (limit-stop))) sp cur
        (addr (stop+4)) (addr (limit-stop-4)) (addr kind.tag) := by
  obtain ⟨bound,last⟩ := tail.ends
  obtain ⟨u,start,one⟩ := enter (mask := mask) (d := d) h (enough (by omega) (by omega))
  obtain ⟨v,loop,two⟩ := tail.run src room signed u s.cells
  rw [show limit-(j+4)+4 = limit-j by omega] at loop
  have cursor : v.get 8 = .lit cur := two.2.1.trans (one.2.1.trans h.cursor)
  have stack : v.get 2 = .lit sp := two.1.trans (one.1.trans h.stack)
  have write := remember (mask := mask) (cs := s.cells) (p := addr stop) (n := addr (limit-stop))
    v frame cursor
  let rest := saved s.cells cur (addr stop) (addr (limit-stop))
  obtain ⟨t,done,post,mem⟩ := finish (len := limit-stop) kind v frame stack cursor (by omega)
    (bytes src rest last (by cases kind <;> decide))
  have lastStep := High.step done (by kernel_rfl)
  have tailKept : High v t.regs := High.trans (by constructor <;> rfl) lastStep
  refine ⟨t,?_,post,(one.2.2.trans two.2.2).trans tailKept,mem⟩
  rw [show 2*((stop-(j+4))/4)+5 = 2+((2*((stop-(j+4))/4)+1)+2) by omega,
    run_split,start,Option.bind_some,run_split,loop,Option.bind_some,
    Family.run,write,Option.bind_some,Family.run,done,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipTail
