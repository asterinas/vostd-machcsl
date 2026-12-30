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

structure Parent (s : Model) (sp cur out : PAddr) : Prop where
  stack : s.regs.get 2 = .lit ((sp+80)+336)
  result : s.regs.get 8 = .lit out
  cursor : s.regs.get 9 = .lit cur
  count : s.regs.get 20 = .lit 4
  child : s.regs.get 21 = .lit 0x01000000

/-- The caller unwinds its 336-byte frame before testing the return slot. -/
theorem Context.pop (h : Context d xs sp cur out c) (safe : Protects xs ys sp cur)
    (stack : r.get 2 = .lit (sp+80)) :
    ∃ t, Family.step mask d FindTail.restore ⟨r,rejected ys out⟩ = some (returned,t) ∧
      Parent t sp cur out ∧ t.cells = rejected ys out := by
  let a1 := r.set 1 (value xs sp 0)
  let a2 := a1.set 8 (value xs sp 1)
  let a3 := a2.set 9 (value xs sp 2)
  let a4 := a3.set 18 (value xs sp 3)
  let a5 := a4.set 19 (value xs sp 4)
  let a6 := a5.set 20 (value xs sp 5)
  let a7 := a6.set 21 (value xs sp 6)
  let a8 := a7.set 22 (value xs sp 7)
  let a9 := a8.set 23 (value xs sp 8)
  let a10 := a9.set 24 (value xs sp 9)
  let a11 := a10.set 25 (value xs sp 10)
  let a12 := a11.set 26 (value xs sp 11)
  let a13 := a12.set 27 (value xs sp 12)
  let t := a13.set 2 (.lit ((sp+80)+336))
  have add (pc npc : PAddr) : a13.core pc npc (.simple (.addi 2 2 336)) =
      Regs.write npc a13 2 (some (.lit ((sp+80)+336))) := by
    rw [Regs.core,Regs.simple,show a13.get 2 = .lit (sp+80) from stack]; rfl
  have ret : t.get 1 = .lit returned := h.link
  refine ⟨⟨t,rejected ys out⟩,?_,⟨rfl,h.base,h.cursor,h.count,h.child⟩,rfl⟩
  change Family.sites mask d FindTail.restore ⟨r,rejected ys out⟩ code = _
  unfold code
  rw [SkipEnter.load 1 2 328 (value xs sp 0) stack (h.kept safe 0).load,
    SkipEnter.load (r := a1) 8 2 320 (value xs sp 1) stack (h.kept safe 1).load,
    SkipEnter.load (r := a2) 9 2 312 (value xs sp 2) stack (h.kept safe 2).load,
    SkipEnter.load (r := a3) 18 2 304 (value xs sp 3) stack (h.kept safe 3).load,
    SkipEnter.load (r := a4) 19 2 296 (value xs sp 4) stack (h.kept safe 4).load,
    SkipEnter.load (r := a5) 20 2 288 (value xs sp 5) stack (h.kept safe 5).load,
    SkipEnter.load (r := a6) 21 2 280 (value xs sp 6) stack (h.kept safe 6).load,
    SkipEnter.load (r := a7) 22 2 272 (value xs sp 7) stack (h.kept safe 7).load,
    SkipEnter.load (r := a8) 23 2 264 (value xs sp 8) stack (h.kept safe 8).load,
    SkipEnter.load (r := a9) 24 2 256 (value xs sp 9) stack (h.kept safe 9).load,
    SkipEnter.load (r := a10) 25 2 248 (value xs sp 10) stack (h.kept safe 10).load,
    SkipEnter.load (r := a11) 26 2 240 (value xs sp 11) stack (h.kept safe 11).load,
    SkipEnter.load (r := a12) 27 2 232 (value xs sp 12) stack (h.kept safe 12).load,
    assign (.simple (.addi 2 2 336)) 2 (.lit ((sp+80)+336)) (add _ _)]
  let last := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [251],rv_pc% KA.nodeFind [252]]
  change Family.sites mask d (rv_pc% KA.nodeFind [251]) ⟨t,rejected ys out⟩ last = _
  unfold last
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.nodeFind [251]) (rv_pc% KA.nodeFind [252]) ⟨t,rejected ys out⟩
    (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ret]
  change some (jumpPc (returned+0),Model.mk t (rejected ys out)) = _
  rw [show returned + 0 = returned from BitVec.add_zero _,Ascii.jump_eq (by decide +kernel)]

end M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
