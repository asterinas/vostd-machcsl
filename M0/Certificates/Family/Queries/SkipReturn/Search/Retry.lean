import M0.Certificates.Family.Queries.SkipReturn.Search.Pop

/-! Read the miss slot and continue with the next sibling at the updated position. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur out : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

private def testCode := rv_sites% KA.snapshot [returned,rv_pc% KA.nodeFind [357]]
private def guardCode := rv_sites% KA.snapshot [retry,FindTail.inspect]

/-- The enclosing call observes a miss, reloads the remaining length
from the advanced stream, and reaches the child discriminator again. -/
theorem retryStep (h : Parent s xs sp cur out)
    (missing : Slot s.cells (out+0) (.lit 0))
    (pos : SkipEnter.Position s.cells cur j len)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.run mask d returned s 2 = some (FindTail.inspect,t) ∧
      FindTail.Input d t cur out j len ∧ t.cells = s.cells ∧ Parent t xs sp cur out := by
  have enough : bcond .BLTU (addr len) 4 = false := by
    simp only [bcond,BitVec.ult,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact decide_eq_false (Nat.not_lt.mpr room)
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit 0)
    let t := a.set 10 (.lit (addr len))
    have test : Family.step mask d returned ⟨r,cs⟩ = some (retry,⟨a,cs⟩) := by
      change Family.sites mask d returned ⟨r,cs⟩ testCode = _
      unfold testCode
      rw [SkipEnter.load 10 8 0 (.lit 0) h.result missing.load]
      rfl
    have guard : Family.step mask d retry ⟨a,cs⟩ = some (FindTail.inspect,⟨t,cs⟩) := by
      change Family.sites mask d retry ⟨a,cs⟩ guardCode = _
      unfold guardCode
      rw [SkipEnter.load (r := a) 10 9 8 (.lit (addr len)) h.cursor pos.left.load,Family.sites,
        ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
      change (act d (rv_pc% KA.nodeFind [333]) FindTail.inspect ⟨t,cs⟩
        (.core (.simple (.branch .BLTU 10 20 7930)))).bind _ = _
      have cnt : t.get 20 = .lit 4 := h.count
      simp only [act,Regs.core,Regs.simple,cnt]
      change some ((if bcond .BLTU (addr len) 4 then
        (rv_pc% KA.nodeFind [333]) + ((7930#13).signExtend 64)
        else FindTail.inspect),Model.mk t cs) = _
      rw [enough]; rfl
    refine ⟨⟨t,cs⟩,?_,⟨h.cursor,h.result,rfl,h.child,pos.ptr.load⟩,rfl,
      ⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,h.count,h.child,h.parentPtr,h.parentSize⟩⟩
    rw [Family.run,test,Option.bind_some,Family.run,guard,Option.bind_some,Family.run]

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

theorem Context.inspectAt (h : Context d xs sp cur out c)
    (ok : Layout sp cur) (post : Output s sp cur c j len) (safe : Protects xs s.cells sp cur)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.run mask d (jumpPc c.ra) s 4 = some (FindTail.inspect,t) ∧
      FindTail.Input d t cur out j len ∧ Slot t.cells (out+0) (.lit 0) ∧
      SkipEnter.Position t.cells cur j len ∧ Parent t xs sp cur out ∧
      t.cells = rejected s.cells out := by
  have miss := h.signal (mask := mask) post
  obtain ⟨u,unwind,par,mem⟩ := h.pop (mask := mask) safe post.stack
  have zero : Slot u.cells (out+0) (.lit 0) := by
    rw [mem]; exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.writable
  have pos : SkipEnter.Position u.cells cur j len := by
    rw [mem]
    have := ok.cursor
    have := h.separate
    refine ⟨post.ptr.put _ ?_,post.left.put _ ?_⟩ <;>
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq] <;> omega
  obtain ⟨v,test,ready,unchanged,live⟩ := retryStep (mask := mask) (d := d) par zero pos room small
  refine ⟨v,?_,ready,by rw [unchanged]; exact zero,by rw [unchanged]; exact pos,
    live,unchanged.trans mem⟩
  rw [Family.run,miss,Option.bind_some,Family.run,unwind,Option.bind_some]
  exact test

theorem Context.continueAt (src : Source d dt) (h : Context d xs sp cur out c)
    (ok : Layout sp cur) (post : Output s sp cur c j len) (safe : Protects xs s.cells sp cur)
    (room : 4 ≤ len) (small : len < 2^64) (word : Word dt mask j 1) :
    ∃ t, Family.run mask d (jumpPc c.ra) s 5 = some (FindTail.descend,t) ∧
      Slot t.cells (out+0) (.lit 0) ∧ SkipEnter.Position t.cells cur j len ∧
      Parent t xs sp cur out ∧ t.cells = rejected s.cells out := by
  obtain ⟨v,test,ready,zero,pos,live,unchanged⟩ := h.inspectAt (mask:=mask) ok post safe room small
  obtain ⟨t,nextTag,equal,stable⟩ := FindTail.immediate src ready word
  refine ⟨t,?_,by rw [equal]; exact zero,by rw [equal]; exact pos,
    ⟨(stable 2 (by decide)).trans live.stack,(stable 8 (by decide)).trans live.result,
      (stable 9 (by decide)).trans live.cursor,(stable 18 (by decide)).trans live.device,
      (stable 22 (by decide)).trans live.path,(stable 24 (by decide)).trans live.width,
      (stable 20 (by decide)).trans live.count,(stable 21 (by decide)).trans live.child,
      (stable 19 (by decide)).trans live.parentPtr,(stable 26 (by decide)).trans live.parentSize⟩,
    equal.trans unchanged⟩
  change Family.run mask d (jumpPc c.ra) s (4+1) = _
  rw [run_split,test,Option.bind_some,Family.run,nextTag,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
