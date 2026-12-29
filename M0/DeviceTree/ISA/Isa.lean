import M0.Layout.FdtKeys
import M0.Runtime.Reloc.Run
import M0.Runtime.Init.KernelInit.Isa

/-! One extension-list scan. The start address of the property is symbolic. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Isa

def size := 121

/-- rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_zihpm_zawrs_zfa_zca_zcd_zba_zbb_zbc_zbs_sstc_svadu -/
def text (j : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (0x75646176735f637473735f73627a5f63627a5f62627a5f61627a5f64637a5f61637a5f61667a5f737277617a5f6d7068697a5f6573756170746e6968697a5f6c746e746e6968697a5f6965636e6566697a5f727363697a5f72746e63697a5f7a6f6263697a5f6d6f6263697a5f68636466616d6934367672 >>> (8*j))

def off := 0x3c70

def permit (b j : Nat) : Bool :=
  (b-0x80 ≤ j && j < b) || (b+8 ≤ j && j < b+0x50) || (b+0x1d8 ≤ j && j < b+0x21a)

def writable := permit off

def input (ro : Bytes) : Data := ⟨text,size,KernelInit.Isa.projectRO ro,writable,fun _ _ => none⟩

def entry := rv_pc% KA.extensionInit [320]
def exitPC := rv_pc% KA.extensionInit [590]
def count := 2822
def table := FdtKeys.table

def regs := (((Regs.init.set 2 (.lit KernelInit.frameSP)).set 9 (.lit 1)).set
  22 (.lit table)).set 27 (.lit 4)

def cell (i : Nat) (v : PAddr) : Cell := ⟨off + i,8,.lit v⟩
def start : Model := ⟨regs,[⟨off+0x128,8,.ptr 0⟩,cell 0x130 121,
  cell 0x50 0x32337672,cell 0x58 0x5f0000005f,cell 0x60 0xb20]⟩

structure Output where
  sp : Value
  gp : Value
  tp : Value
  fp : Value
  s1 : Value
  s2 : Value
  s5 : Value
  s11 : Value
  low : Option Value
  high : Option Value

def project (s : Model) : Output :=
  ⟨s.regs.get 2,s.regs.get 3,s.regs.get 4,s.regs.get 8,s.regs.get 9,s.regs.get 18,
    s.regs.get 21,s.regs.get 27,lookup (off+0x40) 8 s.cells,lookup (off+0x18) 8 s.cells⟩

def result : Output :=
  ⟨.lit KernelInit.frameSP,.reg 3,.reg 4,.reg 8,.lit 1,.lit 116,.lit 111,.lit 4,
    some (.lit KernelInit.Isa.low),some (.lit KernelInit.Isa.high)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem certificate (ro : Bytes) :
    (run program (input ro) entry start count).map (fun q => (q.1,project q.2)) =
      some (exitPC,result) := by
  kernel_rfl

end Isa

end M0.Runtime.Reloc
