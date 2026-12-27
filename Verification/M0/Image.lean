import M0.Runtime.Verification
import MachCSL.Binary.Embed

/-! The ELF and its linked code are shared by the launch proofs and
the optional regressions. Lake tracks the original binary as an input. -/
namespace M0.Artifact
open MachCSL

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
theorem loadable : elf.load.isSome = true := by decide +kernel
def image : Image := elf.load.get loadable
theorem loaded : elf.load = some image := (Option.some_get loadable).symm

-- Prove the individual facts first. In particular, entry and page table
-- words can be used without importing the instruction semantics into their proofs.
theorem entry : image.entry = 0x80200000 := by decide +kernel
theorem prefix_code : Bare.matchesELF image Bare.entryPC Bare.prefixRows = true := by decide +kernel
theorem switch_code : Switch.codeOK image Switch.rows = true := by decide +kernel
theorem identity_word : image.pte [] KA.rootPageTable = bootLeaf 0 := by decide +kernel
theorem high_word : image.word highPA.toNat = highRow.word := by decide +kernel
theorem bss_code : Mapped.codeOK image Bss.rows = true := by decide +kernel
theorem layout : image.layoutOK = true := by decide +kernel
theorem bss_layout : image.bssLayoutOK = true := by decide +kernel
theorem linear_word : image.pte [] (KA.rootPageTable + 0x800) = bootLeaf 0 := by decide +kernel
theorem rust_code : Mapped.codeOK image Rust.entryRows = true := by decide +kernel
theorem rust_layout : image.rustLayoutOK = true := by decide +kernel

theorem linked_console : Runtime.Console image :=
  ⟨⟨entry, prefix_code, switch_code, identity_word, high_word, bss_code, layout, bss_layout,
    linear_word⟩, rust_code, rust_layout⟩

theorem sbi_layout : image.sbiLayoutOK = true := by decide +kernel
theorem fdt_layout : image.fdtLayoutOK = true := by decide +kernel
theorem sbi_code : Mapped.codeOK image Sbi.rows = true := by decide +kernel
theorem after_code : Mapped.codeOK image Rust.afterRows = true := by decide +kernel
theorem fdt_code : Mapped.codeOK image Rust.Fdt.rows = true := by decide +kernel

theorem linked_parser : Runtime.Parser image :=
  ⟨linked_console, sbi_code, after_code, fdt_code, sbi_layout, fdt_layout⟩

theorem post_code : Mapped.codeOK image Rust.PostFdt.rows = true := by decide +kernel
theorem post_layout : image.postFdtLayoutOK = true := by decide +kernel

theorem linked_once : Runtime.OnceCode image := ⟨linked_parser, post_code, post_layout⟩

theorem early_layout : image.earlyLayoutOK = true := by decide +kernel

theorem linked_chosen_call : Runtime.ChosenCode image :=
  ⟨linked_once, by decide +kernel, by decide +kernel, early_layout⟩

theorem linked : Runtime.FindCode image :=
  ⟨linked_chosen_call, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 40000000 in
theorem code : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end M0.Artifact
