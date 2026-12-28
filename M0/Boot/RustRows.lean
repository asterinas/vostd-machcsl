import M0.Boot.Paging.Switch

/-! Checked ELF fetch windows for the first Rust function, `riscv_boot`.
These rows include only the path taken with SIE clear, a live serial
port, and an initially free console lock. Each compressed instruction
records the whole four-byte window fetched by the model. -/

namespace M0.Rust

open MachCSL LeanRV64D M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entry : Addr := KA.riscv_boot
def serialPA : Addr := (KA.highPA KA.serialPort)
def serialVA : Addr := KA.serialPort
def stackVA : Addr := (KA.sp - 0x80)
def firstCall : Addr := KA.riscv_boot + 0x72
def afterPrint : Addr := KA.riscv_boot + 0x114

def prologueRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot, KA.riscv_boot + 0x12]

def serialRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x12, KA.riscv_boot + 0x28]

def maskRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x2e, KA.riscv_boot + 0x40]

def lockRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x40, KA.riscv_boot + 0x50,
    KA.riscv_boot + 0x64, KA.riscv_boot + 0x72]

def entryRows : Switch.Code := prologueRows ++ serialRows ++ maskRows ++ lockRows

theorem entry_count : entryRows.length = 28 := by decide +kernel

def releaseRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x114, KA.riscv_boot + 0x11e]

def callRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot + 0x124, KA.riscv_boot + 0x13e]

def afterRows : Switch.Code := releaseRows ++ callRows

theorem after_count : afterRows.length = 11 := by decide +kernel

end M0.Rust
