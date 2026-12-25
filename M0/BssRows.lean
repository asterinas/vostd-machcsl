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

def loopPC : Addr := 0xffffffff8025e1b2
def exitPC : Addr := 0xffffffff8025e1be
def rustPC : Addr := 0xffffffff802605de

def setupRows : Switch.Code :=
  [(0xffffffff8025e1a6, base 0x82e28293 (.addi 5 5 0x82e)),
   (0xffffffff8025e1aa, base 0x00031317 (.auipc 6 0x31)),
   (0xffffffff8025e1ae, base 0x41e30313 (.addi 6 6 0x41e))]

def testRows : Switch.Code :=
  [(loopPC, base 0x0062f663 (.branch .BGEU 5 6 12))]

def storeRows : Switch.Code :=
  [(0xffffffff8025e1b6, base 0x00028023 (.explicit (.STORE (0, .Regidx 0, .Regidx 5, 1))))]

def nextRows : Switch.Code :=
  [(0xffffffff8025e1ba, short 0xbfdd0285 (.C_ADDI (1, .Regidx 5)) (.addi 5 5 1)),
   (0xffffffff8025e1bc, short 0xd197bfdd (.C_J 0x7fb) (.explicit (.JAL (0x1ffff6, .Regidx 0))))]

def loopRows := testRows ++ (storeRows ++ nextRows)

def exitRows : Switch.Code :=
  [(exitPC, base 0x0002d197 (.auipc 3 0x2d)),
   (0xffffffff8025e1c2, base 0x24a18193 (.addi 3 3 0x24a)),
   (0xffffffff8025e1c6, base 0x00002297 (.auipc 5 2)),
   (0xffffffff8025e1ca, base 0x41828293 (.addi 5 5 0x418)),
   (0xffffffff8025e1ce, short 0xa0018282 (.C_JR (.Regidx 5))
     (.explicit (.JALR (0, .Regidx 5, .Regidx 0))))]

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
