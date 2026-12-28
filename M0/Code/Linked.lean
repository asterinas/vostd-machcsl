import M0.Code.Image
import M0.Layout.KernelLayout

/-! Instantiate the layout only at the boundary between symbolic
proofs and the selected ELF. No file I/O is required here. -/

namespace M0.KA
open MachCSL

def linked : KernelLayout where
  entry := _start
  kernelBase := kernelBase
  physBase := _start
  rootPageTable := rootPageTable
  bootL3 := bootL3
  fallbackL3 := fallbackL3
  bootL2 := bootL2
  stackBottom := stackBottom
  stackTop := stackTop
  high := bsp_boot_virt
  bssLoop := bsp_zero_bss_loop
  bssExit := bsp_zero_bss_end
  bssStart := bssStart
  bssEnd := bssEnd
  loadedOffset := loadedOffset
  cpuLocal := cpuLocal
  riscvBoot := riscv_boot
  memcpy := memcpy
  memcpyImpl := memcpyImpl
  parseRegions := parse_memory_regions
  deviceTree := deviceTree
  earlyInfo := earlyInfo

theorem valid : linked.Valid := by constructor <;> decide +kernel

/-- Link-time stack addresses before and after enabling the high mapping. -/
def sp : BitVec 64 := linked.highStack
def highPA (va : BitVec 64) := linked.phys va

def rootPPN := linked.rootPageTable.extractLsb' 12 44
def l3PPN := linked.bootL3.extractLsb' 12 44
def fallbackPPN := linked.fallbackL3.extractLsb' 12 44
def l2PPN := linked.bootL2.extractLsb' 12 44
def basePPN := linked.physBase.extractLsb' 12 44

end M0.KA
