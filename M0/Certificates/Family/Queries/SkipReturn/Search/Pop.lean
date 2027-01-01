import M0.Certificates.Family.Queries.SkipReturn.Search.Context

/-! Restore the parent find_node invocation after the unsuccessful child. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur out : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

private def code := rv_sites% KA.snapshot [FindTail.restore,rv_pc% KA.nodeFind [252]]

structure Parent (s : Model) (xs : Cells) (sp cur out : PAddr) : Prop where
  stack : s.regs.get 2 = .lit ((sp+80)+336)
  result : s.regs.get 8 = .lit out
  cursor : s.regs.get 9 = .lit cur
  device : s.regs.get 18 = value xs sp 3
  path : s.regs.get 22 = value xs sp 7
  width : s.regs.get 24 = value xs sp 9
  count : s.regs.get 20 = .lit 4
  child : s.regs.get 21 = .lit 0x01000000
  parentPtr : s.regs.get 19 = value xs sp 4
  parentSize : s.regs.get 26 = value xs sp 11

def restored (r : Regs) (sp : PAddr) (vals : Fin 13 → Value) : Regs :=
  let a1 := r.set 1 (vals 0)
  let a2 := a1.set 8 (vals 1)
  let a3 := a2.set 9 (vals 2)
  let a4 := a3.set 18 (vals 3)
  let a5 := a4.set 19 (vals 4)
  let a6 := a5.set 20 (vals 5)
  let a7 := a6.set 21 (vals 6)
  let a8 := a7.set 22 (vals 7)
  let a9 := a8.set 23 (vals 8)
  let a10 := a9.set 24 (vals 9)
  let a11 := a10.set 25 (vals 10)
  let a12 := a11.set 26 (vals 11)
  let a13 := a12.set 27 (vals 12)
  let t := a13.set 2 (.lit ((sp+80)+336))
  t

/-- The recursive search and the outer /chosen lookup share this epilogue.
Each restores the thirteen saved words and pops a 336-byte frame. -/
theorem restoreStep {vals : Fin 13 → Value} {ra : PAddr}
    (slots : ∀ i, Slot ys (slot sp i) (vals i)) (stack : r.get 2 = .lit (sp+80))
    (link : vals 0 = .lit ra) (aligned : ra.toNat % 2 = 0) :
    Family.step mask d FindTail.restore ⟨r,ys⟩ = some (ra,⟨restored r sp vals,ys⟩) := by
  let a1 := r.set 1 (vals 0)
  let a2 := a1.set 8 (vals 1)
  let a3 := a2.set 9 (vals 2)
  let a4 := a3.set 18 (vals 3)
  let a5 := a4.set 19 (vals 4)
  let a6 := a5.set 20 (vals 5)
  let a7 := a6.set 21 (vals 6)
  let a8 := a7.set 22 (vals 7)
  let a9 := a8.set 23 (vals 8)
  let a10 := a9.set 24 (vals 9)
  let a11 := a10.set 25 (vals 10)
  let a12 := a11.set 26 (vals 11)
  let a13 := a12.set 27 (vals 12)
  let t := a13.set 2 (.lit ((sp+80)+336))
  have add (pc npc : PAddr) : a13.core pc npc (.simple (.addi 2 2 336)) =
      Regs.write npc a13 2 (some (.lit ((sp+80)+336))) := by
    rw [Regs.core,Regs.simple,show a13.get 2 = .lit (sp+80) from stack]; rfl
  have ret : t.get 1 = .lit ra := link
  change Family.sites mask d FindTail.restore ⟨r,ys⟩ code = _
  unfold code
  rw [SkipEnter.load 1 2 328 (vals 0) stack (slots 0).load,
    SkipEnter.load (r := a1) 8 2 320 (vals 1) stack (slots 1).load,
    SkipEnter.load (r := a2) 9 2 312 (vals 2) stack (slots 2).load,
    SkipEnter.load (r := a3) 18 2 304 (vals 3) stack (slots 3).load,
    SkipEnter.load (r := a4) 19 2 296 (vals 4) stack (slots 4).load,
    SkipEnter.load (r := a5) 20 2 288 (vals 5) stack (slots 5).load,
    SkipEnter.load (r := a6) 21 2 280 (vals 6) stack (slots 6).load,
    SkipEnter.load (r := a7) 22 2 272 (vals 7) stack (slots 7).load,
    SkipEnter.load (r := a8) 23 2 264 (vals 8) stack (slots 8).load,
    SkipEnter.load (r := a9) 24 2 256 (vals 9) stack (slots 9).load,
    SkipEnter.load (r := a10) 25 2 248 (vals 10) stack (slots 10).load,
    SkipEnter.load (r := a11) 26 2 240 (vals 11) stack (slots 11).load,
    SkipEnter.load (r := a12) 27 2 232 (vals 12) stack (slots 12).load,
    assign (.simple (.addi 2 2 336)) 2 (.lit ((sp+80)+336)) (add _ _)]
  let last := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [251],rv_pc% KA.nodeFind [252]]
  change Family.sites mask d (rv_pc% KA.nodeFind [251]) ⟨t,ys⟩ last = _
  unfold last
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.nodeFind [251]) (rv_pc% KA.nodeFind [252]) ⟨t,ys⟩
    (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ret]
  change some (jumpPc (ra+0),Model.mk t (ys)) = _
  rw [show ra + 0 = ra from BitVec.add_zero _,Ascii.jump_eq aligned]
  rfl

/-- The caller unwinds its 336-byte frame before testing the return slot. -/
theorem Context.pop (h : Context d xs sp cur out c) (safe : Protects xs ys sp cur)
    (stack : r.get 2 = .lit (sp+80)) :
    ∃ t, Family.step mask d FindTail.restore ⟨r,rejected ys out⟩ = some (returned,t) ∧
      Parent t xs sp cur out ∧ t.cells = rejected ys out := by
  exact ⟨_,restoreStep (h.kept safe) stack h.link (by decide +kernel),
    ⟨rfl,h.base,h.cursor,rfl,rfl,rfl,h.count,h.child,rfl,rfl⟩,rfl⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
