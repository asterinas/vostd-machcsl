import M0.Boot.Paging.Mapped
import M0.Boot.BootProof

/-! The remainder of bsp_boot_virt, including the byte loop and the
non-returning jump into riscv_boot. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def startVA : Addr := KA.bssStart
def endVA : Addr := KA.bssEnd
def startPA : Addr := KA.highPA KA.bssStart
def size : Nat := KA.linked.bssSize

def loopPC : Addr := KA.bsp_zero_bss_loop
def exitPC : Addr := KA.bsp_zero_bss_end
def rustPC : Addr := KA.riscv_boot

def setupRows : Switch.Code :=
  rv_code% KA.snapshot [(rv_pc% KA.bsp_boot_virt [1]), (rv_pc% KA.bsp_boot_virt [4])]

/-- The four instructions contain only relative control transfers.
The very same Sail certificates work at any suitable placement. -/
def testAt (pc : Addr) : Switch.Code :=
  [(pc, rv_row% KA.snapshot [KA.bsp_zero_bss_loop])]

def storeAt (pc : Addr) : Switch.Code :=
  [(pc + 4, rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_loop [1])])]

def nextAt (pc : Addr) : Switch.Code :=
  [(pc + 8, rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_loop [2])]),
   (pc + 10, rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_loop [3])])]

def loopAt (pc : Addr) := testAt pc ++ (storeAt pc ++ nextAt pc)

def testRows := testAt loopPC
def storeRows := storeAt loopPC
def nextRows := nextAt loopPC
def loopRows := loopAt loopPC

def exitRows : Switch.Code :=
  rv_code% KA.snapshot [KA.bsp_zero_bss_end, (rv_pc% KA.bsp_zero_bss_end [5])]

def rows := setupRows ++ loopRows ++ exitRows

theorem row_count : rows.length = 12 := by decide +kernel

/-- The byte addresses are physical. No assumption on the old contents
is needed to establish that bsp_zero_bss_loop clears every byte. -/
def region [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (pa : Addr) (bytes : Nat → BitVec 8) : Nat → IProp GF
  | 0 => iprop(emp)
  | n+1 => iprop(bytesPointsTo pa 1 (DFrac.own 1) (bytes pa.toNat) ∗ region (pa + 1) bytes n)

def cursor (l : KernelLayout) (base : RegMap) (va : Addr) : RegMap :=
  (base.set 6 l.bssEnd).set 5 va

def atPtr (r : RegMap) (va : Addr) : RegMap := cursor KA.linked (M0.finalRegs r) va

def rustRegs (r : RegMap) : RegMap :=
  ((atPtr r endVA).set 3 KA.cpuLocal).set 5 rustPC

end M0.Bss
