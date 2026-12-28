import M0.Runtime.Certificate
import M0.DeviceTree.Parser.FdtProof

/-! The remaining executable windows and data slots up to the return
from Fdt::from_ptr depend on the same ELF, across all supported boards. -/

namespace M0.Runtime
open MachCSL M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure Parser [platform : Board] (img : Image) : Prop extends Console img where
  calls : codeOK img Sbi.rows = true
  afterPrint : codeOK img Rust.afterRows = true
  constructorOK : codeOK img Rust.Fdt.rows = true
  sbiLayout : img.sbiLayoutOK = true
  fdtLayout : img.fdtLayoutOK = true

theorem Parser.onBoard {source : Board} [platform : Board] [BootWindow] {img : Image}
    (h : @Parser source img) : Parser img := by
  obtain ⟨base, calls, afterPrint, ctor, hs, hf⟩ := h
  refine ⟨Console.onBoard base, calls, afterPrint, ctor, ?_, ?_⟩
  · simp only [Image.sbiLayoutOK, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨moveCode hs.1.1 (by decide +kernel), moveCode hs.1.2 (by decide +kernel)⟩,
      moveSlots hs.2 (by decide +kernel)⟩
  · simp only [Image.fdtLayoutOK, Bool.and_eq_true] at hf ⊢
    exact ⟨moveCode hf.1 (by decide +kernel), moveSlots hf.2 (by decide +kernel)⟩

end M0.Runtime
