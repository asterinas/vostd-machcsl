import M0.Certificates.Family.Queries.SkipEnter.Name

/-! Pass the discovered name slice, its actual byte length and the
caller-provided result slot to the linked core::str::from_utf8. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open ByteScan (Loop)
variable {size : Nat}

def afterUtf8 := rv_pc% KA.skipNode [59]

structure Utf8 (s : Model) (sp cur : PAddr) (caller : Value) (j len size : Nat) : Prop
    extends Parent s sp cur caller where
  returnAt : s.regs.get 1 = .lit afterUtf8
  result : s.regs.get 10 = .lit (sp+8)
  text : s.regs.get 11 = .ptr (addr j)
  count : s.regs.get 12 = .lit (addr size)
  pos : s.regs.get 18 = .ptr (addr j)
  left : s.regs.get 19 = .lit (addr len)

private def code := rv_sites% KA.snapshot [rv_pc% KA.skipNode [54],afterUtf8]

theorem invoke (h : Found s sp cur caller j len size) :
    ∃ t, Family.step mask d Loop.skip.hit s = some (KA.fromUtf8,t) ∧
      Utf8 t sp cur caller j len size ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 12 (.lit (addr size))
    let b := a.set 10 (.lit (sp+8))
    let t := (((b.set 11 (.ptr (addr j))).set 1 (.lit ((rv_pc% KA.skipNode [57])+0x4000))).set 1
        (.lit afterUtf8))
    have count : r.get 11 = .lit (Node.Name.count size) := h.count
    have sub : act d Loop.skip.hit (rv_pc% KA.skipNode [55]) ⟨r,cs⟩
        (.core (.simple (.sub 12 0 11))) = some (rv_pc% KA.skipNode [55],Model.mk a cs) := by
      have zero : r.get 0 = .lit 0 := rfl
      simp only [act,Regs.core,Regs.simple,Regs.write,zero,count,Value.sub,Node.Name.count,
        Option.bind_some,Value.force_eq]
      change some (_,Model.mk (r.set 12 (.lit ((0:PAddr) - -addr size))) cs) = _
      rw [show (0:PAddr) - -addr size = addr size from (BitVec.zero_sub _).trans BitVec.neg_neg]
    have stack : a.get 2 = .lit sp := h.stack
    have add : act d (rv_pc% KA.skipNode [55]) (rv_pc% KA.skipNode [56]) ⟨a,cs⟩
        (.core (.simple (.addi 10 2 8))) = some (rv_pc% KA.skipNode [56],Model.mk b cs) := by
      simp only [act,Regs.core,Regs.simple,Regs.write,stack,Value.add,Option.bind_some,Value.force_eq]
      rfl
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,h.cursor,h.arg⟩,rfl,rfl,rfl,rfl,h.pos,h.left⟩,rfl⟩
    change Family.sites mask d Loop.skip.hit ⟨r,cs⟩ code = _
    unfold code
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d Loop.skip.hit (rv_pc% KA.skipNode [55]) ⟨r,cs⟩
        (.core (.simple (.sub 12 0 11)))).bind _ = _
    rw [sub,Option.bind_some,Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.skipNode [55]) (rv_pc% KA.skipNode [56]) ⟨a,cs⟩
        (.core (.simple (.addi 10 2 8)))).bind _ = _
    rw [add,Option.bind_some,move (r := b) 11 18 (.ptr (addr j)) h.pos]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter
