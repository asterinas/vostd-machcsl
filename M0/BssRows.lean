import M0.Mapped
import M0.BootProof

/-! The remainder of bsp_boot_virt, including the byte loop and the
non-returning jump into riscv_boot. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def startVA : Addr := 0xffffffff8028b9d0
def endVA : Addr := 0xffffffff8028f5c8
def startPA : Addr := 0x8028b9d0
def size : Nat := 15352

def loopPC : Addr := KA.bsp_zero_bss_loop
def exitPC : Addr := KA.bsp_zero_bss_end
def rustPC : Addr := KA.riscv_boot

def setupRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_boot_virt + 0x4, KA.bsp_boot_virt + 0x10]

def testRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_boot_virt + 0x10, KA.bsp_boot_virt + 0x14]

def storeRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_boot_virt + 0x14, KA.bsp_boot_virt + 0x18]

def nextRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_boot_virt + 0x18, KA.bsp_boot_virt + 0x1c]

def loopRows := testRows ++ (storeRows ++ nextRows)

def exitRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_boot_virt + 0x1c, KA.bsp_boot_virt + 0x2e]

def rows := setupRows ++ loopRows ++ exitRows

theorem row_count : rows.length = 12 := by decide +kernel

/-- The byte addresses are physical. No assumption on the old contents
is needed to establish that bsp_zero_bss_loop clears every byte. -/
def region {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (pa : Addr) (bytes : Nat → BitVec 8) : Nat → IProp GF
  | 0 => iprop(emp)
  | n+1 => iprop(bytesPointsTo pa 1 (DFrac.own 1) (bytes pa.toNat) ∗ region (pa + 1) bytes n)

def atPtr (r : RegMap) (va : Addr) : RegMap := ((M0.finalRegs r).set 6 endVA).set 5 va

def rustRegs (r : RegMap) : RegMap :=
  ((atPtr r endVA).set 3 0xffffffff8028b408).set 5 rustPC

end M0.Bss
