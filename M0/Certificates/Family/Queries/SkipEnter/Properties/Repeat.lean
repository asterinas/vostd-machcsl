import M0.Certificates.Family.Queries.SkipEnter.Properties.Invoke

/-! After a successful parse the next token determines the back edge. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def code := rv_sites% KA.snapshot [check,inspect]

theorem repeatWord (src : Source d dt) (h : Live s sp cur caller)
    (pos : Position s.cells cur j len) (word : Word dt mask j k)
    (tag : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    ∃ t, Family.step mask d check s = some (if k = 3 then call else inspect,t) ∧
      Live t sp cur caller ∧ t.regs.get 10 = s.regs.get 10 ∧ t.cells = s.cells := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src s.cells word tag
  cases s with
  | mk r cs =>
    change ∃ t, Family.sites mask d check ⟨r,cs⟩ code = _ ∧ _
    unfold code
    rw [load 11 8 0 (.ptr (addr j)) h.cursor pos.ptr.load,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 1 (.lit 0) one,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 13 2 (.lit 0) two,
      M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 14 3 (.lit (addr k)) three,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 11 0 (.lit 0) zero,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0]
    rcases tag with rfl|rfl|rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0x01000000,Validate.branch .BEQ 11 18 0x1fce 0x01000000 0x03000000
          call inspect (by rfl) (by exact h.prop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x02000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x02000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0x02000000,Validate.branch .BEQ 11 18 0x1fce 0x02000000 0x03000000
          call inspect (by rfl) (by exact h.prop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x03000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x03000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0x03000000,Validate.branch .BEQ 11 18 0x1fce 0x03000000 0x03000000
          call inspect (by rfl) (by exact h.prop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x04000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x04000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0x04000000,Validate.branch .BEQ 11 18 0x1fce 0x04000000 0x03000000
          call inspect (by rfl) (by exact h.prop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
