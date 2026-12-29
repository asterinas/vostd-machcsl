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
def firstCall : Addr := rv_pc% KA.riscv_boot [35]
def afterPrint : Addr := rv_pc% KA.riscv_boot [84]

def prologueRows : Switch.Code :=
  rv_code% KA.snapshot [KA.riscv_boot, (rv_pc% KA.riscv_boot [7])]

def serialRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [7]), (rv_pc% KA.riscv_boot [14])]

def maskRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [16]), (rv_pc% KA.riscv_boot [22])]

def lockRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [22]), (rv_pc% KA.riscv_boot [26]),
    (rv_pc% KA.riscv_boot [31]), (rv_pc% KA.riscv_boot [35])]

def entryRows : Switch.Code := prologueRows ++ serialRows ++ maskRows ++ lockRows

theorem entry_count : entryRows.length = 28 := by decide +kernel

def releaseRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [84]), (rv_pc% KA.riscv_boot [87])]

def callRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.riscv_boot [89]), (rv_pc% KA.riscv_boot [97])]

def afterRows : Switch.Code := releaseRows ++ callRows

theorem after_count : afterRows.length = 11 := by decide +kernel

end M0.Rust
