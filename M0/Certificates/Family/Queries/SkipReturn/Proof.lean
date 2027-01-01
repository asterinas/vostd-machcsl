import M0.Certificates.Family.Queries.SkipReturn.Restore

/-! Run the final check and epilogue on both ordinary and padded END_NODE. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {c : Caller}

private theorem bypass (h : EndInput s sp cur j len) :
    Family.step mask d check s = some (close,⟨s.regs.set 12 (.lit Nop.mark),s.cells⟩) := by
  let code := rv_sites% KA.snapshot [check,first]
  change Family.sites mask d check s code = _
  unfold code
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change Family.sites mask d (rv_pc% KA.skipNode [142])
    ⟨s.regs.set 12 (.lit Nop.mark),s.cells⟩
    (rv_sites% KA.snapshot [rv_pc% KA.skipNode [142],first]) = _
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.skipNode [142]) first ⟨s.regs.set 12 (.lit Nop.mark),s.cells⟩
    (.core (.simple (.branch .BNE 13 12 58)))).bind _ = _
  have test : (s.regs.set 12 (.lit Nop.mark)).get 13 = .lit 0x02000000 := h.token
  simp only [act,Regs.core,Regs.simple,test]
  rfl

private theorem leave {t : Model} {cs : Cells} (frame : Frame d sp cur)
    (layout : Layout sp cur) (h : Saved cs sp c) (a : t.regs.get 2 = .lit sp)
    (cells : t.cells = written cs sp cur (addr j) (addr len) 2) :
    ∃ u, Family.step mask d restore t = some (jumpPc c.ra,u) ∧
      Output u sp cur c j len ∧ u.cells = t.cells := by
  have slots : Saved t.cells sp c := by rw [cells]; exact h.write layout
  obtain ⟨u,step,post,eq⟩ := pop (mask := mask) (d := d) a slots
  have cursor := updated (cs := cs) (p := addr j) (n := addr len) frame layout
  exact ⟨u,step,⟨post,by rw [eq,cells]; exact cursor.1,by rw [eq,cells]; exact cursor.2⟩,eq⟩

/-- END_NODE right after property scanning or the last recursive return. -/
theorem direct (src : Source d dt) (frame : Frame d sp cur)
    (layout : Layout sp cur) (slots : Saved s.cells sp c)
    (h : EndInput s sp cur j len) (word : Word dt mask j 2) (room : 4 ≤ len) :
    ∃ t, Family.run mask d check s 3 = some (jumpPc c.ra,t) ∧
      Output t sp cur c (j+4) (len-4) ∧
      High s.regs t.regs ∧ t.cells = written s.cells sp cur (addr (j+4)) (addr (len-4)) 2 := by
  obtain ⟨u,read,endToken,commit⟩ := finishAt (j := j) (len := len) .endNode
    (s.regs.set 12 (.lit Nop.mark)) frame h.stack h.cursor h.left h.ptr room
    (SkipTail.bytes src s.cells word (by decide))
  obtain ⟨v,back,result,same⟩ := leave (mask := mask) frame layout slots endToken.stack commit
  have high : High s.regs u.regs := High.trans (by constructor <;> rfl)
    (High.step read (by kernel_rfl))
  refine ⟨v,?_,result,high.trans (High.step back (by kernel_rfl)),same.trans commit⟩
  rw [Family.run,bypass h,Option.bind_some,Family.run,read,Option.bind_some]
  change Family.run mask d restore u 1 = _
  rw [Family.run,back,Option.bind_some,Family.run]

def cost (j stop : Nat) := if j = stop then 4 else SkipTail.blocks j stop + 1

def previous (cs : Cells) (cur : PAddr) (j stop limit : Nat) :=
  if j = stop then cs else saved cs cur (addr stop) (addr (limit-stop))

/-- A normal structural tail accepts zero or more NOPs and consumes the
END_NODE. The return PC comes from the saved ra, including for nested calls. -/
theorem exit (src : Source d dt) (frame : Frame d sp cur)
    (layout : Layout sp cur) (slots : Saved s.cells sp c)
    (h : Returned d s sp cur j (limit-j)) (tail : Tail dt mask j stop .endNode)
    (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ t, Family.run mask d afterChild s (cost j stop) = some (jumpPc c.ra,t) ∧
      Output t sp cur c (stop+4) (limit-stop-4) ∧
      High s.regs t.regs ∧ t.cells = written (previous s.cells cur j stop limit) sp cur
        (addr (stop+4)) (addr (limit-stop-4)) 2 := by
  cases tail with
  | last word =>
    obtain ⟨u,step,a,b,_,e,f,g,_,_,cells⟩ := inspectTag src h word (by decide)
    have ready : EndInput u sp cur j (limit-j) := ⟨a,b,e,f,g⟩
    obtain ⟨v,path,post,high,last⟩ := direct src frame layout
      (show Saved u.cells sp c by rw [cells]; exact slots) ready word (by omega)
    refine ⟨v,?_,post,(High.step step (by kernel_rfl)).trans high,?_⟩
    · rw [cost,ite_eq_left rfl,Family.run,step,Option.bind_some]
      exact path
    rw [previous,ite_eq_left rfl,last,cells]
  | pad word tail =>
    have neq : j ≠ stop := by have := tail.ends.1; omega
    obtain ⟨u,path,post,high,commit⟩ := SkipTail.run src frame h word tail room signed
    have first : Saved (saved s.cells cur (addr stop) (addr (limit-stop))) sp c :=
      slots.save layout
    obtain ⟨v,back,result,same⟩ := leave (mask := mask) frame layout first post.stack commit
    refine ⟨v,?_,result,high.trans (High.step back (by kernel_rfl)),?_⟩
    · rw [cost,ite_eq_right neq,run_split,path,Option.bind_some]
      change Family.run mask d restore u 1 = _
      rw [Family.run,back,Option.bind_some,Family.run]
    rw [previous,ite_eq_right neq]
    exact same.trans commit

end M0.Runtime.Reloc.Family.Queries.SkipReturn
