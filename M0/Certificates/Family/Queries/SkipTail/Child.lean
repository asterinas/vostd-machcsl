import M0.Certificates.Family.Queries.SkipTail.Proof

/-! Inspect the next token after a recursive child call. Here a NOP fails
the BEGIN_NODE test, even if a further child follows the padding. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

structure Returned (d : Data) (s : Model) (sp cur : PAddr) (j len : Nat) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 8 = .lit cur
  left : s.regs.get 10 = .lit (addr len)
  child : s.regs.get 18 = .lit 0x01000000
  ptr : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j))

private def code := rv_sites% KA.snapshot [afterChild,check]
private def rest := rv_sites% KA.snapshot [rv_pc% KA.skipNode [130],check]

private theorem load (r : Regs) (atCursor : r.get 8 = .lit cur)
    (ptr : fetch d cs .ld (.lit (cur+0)) = some (.ptr p)) :
    Family.step mask d afterChild ⟨r,cs⟩ =
      Family.sites mask d (rv_pc% KA.skipNode [130]) ⟨r.set 11 (.ptr p),cs⟩ rest := by
  have exec : act d afterChild (rv_pc% KA.skipNode [130]) ⟨r,cs⟩ (.load .ld 11 8 0) =
      some (rv_pc% KA.skipNode [130],Model.mk (r.set 11 (.ptr p)) cs) := by
    rw [act,ite_eq_left (by decide),atCursor]
    change (fetch d cs .ld (.lit (cur+0))).bind
      (fun v => some (rv_pc% KA.skipNode [130],Model.mk (r.set 11 v) cs)) = _
    rw [ptr]
    rfl
  have free : permits mask ⟨r,cs⟩ (.load .ld 11 8 0) = true := by
    rw [permits,atCursor]; rfl
  change Family.sites mask d afterChild ⟨r,cs⟩ code = _
  unfold code
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,free⟩]
  change (act d afterChild (rv_pc% KA.skipNode [130]) ⟨r,cs⟩ (.load .ld 11 8 0)).bind _ = _
  rw [exec,Option.bind_some]
  rfl

def sibling := rv_pc% KA.skipNode [123]

private theorem branch {s : Model} {tag : Nat} (isTag : tag = 1 ∨ tag = 2 ∨ tag = 4)
    (h : s.regs.get 13 = .lit (addr tag <<< 24))
    (b : s.regs.get 18 = .lit 0x01000000) :
    Family.sites mask d (rv_pc% KA.skipNode [140]) s
      (rv_sites% KA.snapshot [rv_pc% KA.skipNode [140],check]) =
        some (if tag = 1 then sibling else check,s) := by
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.skipNode [140]) check s
    (.core (.simple (.branch .BEQ 13 18 8144)))).bind _ = _
  simp only [act,Regs.core,Regs.simple,h,b]
  rcases isTag with rfl|rfl|rfl <;> rfl

/-- The same four loads and comparison dispatch the next child, an
immediate end, or the padding loop after a child's return. -/
theorem inspectTag {tag : Nat} (src : Source d dt) (h : Returned d s sp cur j len)
    (word : Word dt mask j tag) (isTag : tag = 1 ∨ tag = 2 ∨ tag = 4) :
    ∃ t, Family.step mask d afterChild s = some (if tag = 1 then sibling else check,t) ∧
      t.regs.get 2 = .lit sp ∧ t.regs.get 8 = .lit cur ∧ t.regs.get 9 = s.regs.get 9 ∧
      t.regs.get 10 = .lit (addr len) ∧ t.regs.get 11 = .ptr (addr j) ∧
      t.regs.get 13 = .lit (addr tag <<< 24) ∧ t.regs.get 18 = .lit 0x01000000 ∧
      t.regs.get 19 = s.regs.get 19 ∧ t.cells = s.cells := by
  obtain ⟨one,two,three,zero⟩ := bytes src s.cells word isTag
  cases s with
  | mk r cs =>
    rw [load r h.cursor h.ptr]
    unfold rest
    rw [M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 1 (.lit 0) one,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 13 2 (.lit 0) two,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 14 3 (.lit (addr tag)) three,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 15 0 (.lit 0) zero,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0]
    rcases isTag with rfl|rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000]
      exact ⟨_,branch (tag := 1) (by decide) (by rfl) (by exact h.child),
        h.stack,h.cursor,rfl,h.left,rfl,rfl,h.child,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x02000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x02000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x02000000]
      exact ⟨_,branch (tag := 2) (by decide) (by rfl) (by exact h.child),
        h.stack,h.cursor,rfl,h.left,rfl,rfl,h.child,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x04000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x04000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x04000000]
      exact ⟨_,branch (tag := 4) (by decide) (by rfl) (by exact h.child),
        h.stack,h.cursor,rfl,h.left,rfl,rfl,h.child,rfl,rfl⟩

theorem inspect (src : Source d dt) (h : Returned d s sp cur j len) (nop : Word dt mask j 4) :
    ∃ t, Family.step mask d afterChild s = some (check,t) ∧
      Input t sp cur j len ∧ t.cells = s.cells := by
  obtain ⟨u,step,stack,cursor,_,left,ptr,tag,_,_,cells⟩ := inspectTag src h nop (by decide)
  exact ⟨u,step,⟨stack,cursor,left,ptr,tag⟩,cells⟩

end M0.Runtime.Reloc.Family.Queries.SkipTail
