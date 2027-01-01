import M0.Certificates.Family.Queries.SkipEnter.Call
import M0.Certificates.Family.Queries.SkipReturn.Spec

/-! Dispatch after the property loop. The same first-child guard can hand
off to a recursive invocation, directly to END_NODE, or to padding. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def inspectCode := rv_sites% KA.snapshot [inspect,first]

private theorem test {k : Nat} (src : Source d dt) (h : Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (word : Word dt mask j k) (ok : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.step mask d inspect s = some (if k = 1 then first else SkipTail.check,t) ∧
      Parent t sp cur caller ∧ t.regs.get 18 = .lit 0x01000000 ∧
      t.regs.get 10 = s.regs.get 10 ∧ t.regs.get 11 = .ptr (addr j) ∧
      t.regs.get 13 = .lit (addr (k*2^24)) ∧ t.cells = s.cells := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytes src s.cells word ok
  cases s with
  | mk r cs =>
    change ∃ t, Family.sites mask d inspect ⟨r,cs⟩ inspectCode = _ ∧ _
    unfold inspectCode
    rw [load 11 8 0 (.ptr (addr j)) h.cursor read,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 1 (.lit 0) one,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 13 2 (.lit 0) two,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 14 3 (.lit (addr k)) three,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 15 0 (.lit 0) zero,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0]
    rcases ok with rfl|rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 18 0x01000000]
      exact ⟨_,rfl,⟨h.stack,h.cursor,h.arg⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x02000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x02000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x02000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 18 0x01000000]
      exact ⟨_,rfl,⟨h.stack,h.cursor,h.arg⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x04000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x04000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x04000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 18 0x01000000]
      exact ⟨_,rfl,⟨h.stack,h.cursor,h.arg⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem child (src : Source d dt) (h : Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (word : Word dt mask j 1) :
    ∃ t, Family.run mask d inspect s 3 = some (KA.skipNode,t) ∧ Call s t sp cur caller := by
  obtain ⟨u,step,ready,cmp,_,_,_,same⟩ := test src h read word (.inl rfl)
  obtain ⟨t,body,done⟩ := descend (mask := mask) (d := d) ready cmp
  refine ⟨t,?_,done.toEntry,done.saved,done.ret,done.cells.trans same,
    (High.step step (by kernel_rfl)).trans done.high⟩
  rw [Family.run,step,Option.bind_some]
  exact body

theorem empty (src : Source d dt) (h : Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (left : s.regs.get 10 = .lit (addr len)) (word : Word dt mask j 2) :
    ∃ t, Family.step mask d inspect s = some (SkipTail.check,t) ∧
      SkipReturn.EndInput t sp cur j len ∧ t.cells = s.cells := by
  obtain ⟨t,step,a,_,b,c,e,f⟩ := test src h read word (.inr (.inl rfl))
  exact ⟨t,step,⟨a.stack,a.cursor,b.trans left,c,e⟩,f⟩

theorem padding (src : Source d dt) (h : Parent s sp cur caller)
    (read : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j)))
    (left : s.regs.get 10 = .lit (addr len)) (word : Word dt mask j 4) :
    ∃ t, Family.step mask d inspect s = some (SkipTail.check,t) ∧
      SkipTail.Input t sp cur j len ∧ t.cells = s.cells := by
  obtain ⟨t,step,a,_,b,c,e,f⟩ := test src h read word (.inr (.inr rfl))
  exact ⟨t,step,⟨a.stack,a.cursor,b.trans left,c,e⟩,f⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter
