import M0.Runtime.Metadata.Borrow.Captured.Extensions

/-! The runtime extension mask, shared by the table constructor and
the direct-map leaf encoder. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
open MachCSL M0.Early Metadata.Borrow
open Report (Word)

structure ISA (m : Memory) (word : PAddr) : Prop where
  armed : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  mask : Word m (KA.highPA KA.isaExtensions + 8) 8 word

theorem ISA.ofExtensions (h : Captured.Extensions m) : ∃ word, ISA m word := by
  obtain ⟨x,w⟩ := h.mask
  exact ⟨x,h.ready,w⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
