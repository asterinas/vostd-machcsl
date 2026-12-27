import M0.Boot.Call
import M0.Boot.Prologue
import M0.Code.InitImage

/-! Link-time instantiation for riscv_boot, start_kernel, ostd::init
and cpu::extension::init. The stack and each code base are independent
parameters. The call targets are checked against the encoded immediates. -/
namespace M0.KernelInit
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Mapped.Prologue

def startFrame : Frame 0x10 where
  adjust := rv_row% KA.initSnapshot [KA.startKernel]
  saves :=
    [save 0x10 (rv_row% KA.initSnapshot [KA.startKernel + 0x2]) 1 0x8]
  decoded := rfl
  immediate := by decide +kernel

def initFrame : Frame 0x20 where
  adjust := rv_row% KA.initSnapshot [KA.ostdInit]
  saves :=
    [save 0x20 (rv_row% KA.initSnapshot [KA.ostdInit + 0x2]) 1 0x18,
     save 0x20 (rv_row% KA.initSnapshot [KA.ostdInit + 0x4]) 8 0x10,
     save 0x20 (rv_row% KA.initSnapshot [KA.ostdInit + 0x6]) 9 0x8,
     save 0x20 (rv_row% KA.initSnapshot [KA.ostdInit + 0x8]) 18 0x0]
  decoded := rfl
  immediate := by decide +kernel

def extFrame : Frame 0x2e0 where
  adjust := rv_row% KA.initSnapshot [KA.extensionInit]
  saves :=
    [save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x4]) 1 0x2d8,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x8]) 8 0x2d0,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0xc]) 9 0x2c8,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x10]) 18 0x2c0,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x14]) 19 0x2b8,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x18]) 20 0x2b0,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x1c]) 21 0x2a8,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x20]) 22 0x2a0,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x24]) 23 0x298,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x28]) 24 0x290,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x2c]) 25 0x288,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x30]) 26 0x280,
     save 0x2e0 (rv_row% KA.initSnapshot [KA.extensionInit + 0x34]) 27 0x278]
  decoded := rfl
  immediate := by decide +kernel

def bootCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [KA.riscv_boot + 0x182],
   rv_row% KA.initSnapshot [KA.riscv_boot + 0x186]⟩

theorem bootCall_valid : Call.Valid bootCall := ⟨rfl,rfl,rfl,rfl⟩

def startCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [KA.startKernel + 0x4],
   rv_row% KA.initSnapshot [KA.startKernel + 0x8]⟩

theorem startCall_valid : Call.Valid startCall := ⟨rfl,rfl,rfl,rfl⟩

def initCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [KA.ostdInit + 0xa],
   rv_row% KA.initSnapshot [KA.ostdInit + 0xe]⟩

theorem initCall_valid : Call.Valid initCall := ⟨rfl,rfl,rfl,rfl⟩

def cpusCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [KA.extensionInit + 0x64],
   rv_row% KA.initSnapshot [KA.extensionInit + 0x68]⟩

theorem cpusCall_valid : Call.Valid cpusCall := ⟨rfl,rfl,rfl,rfl⟩

structure Layout where
  kernel : KernelLayout
  startKernel : Addr
  ostdInit : Addr
  extensionInit : Addr

def linked : Layout := ⟨KA.linked, KA.startKernel, KA.ostdInit, KA.extensionInit⟩
def Layout.caller (l : Layout) := l.kernel.riscvBoot + 0x182
def Layout.first (l : Layout) := l.kernel.highStack - 0x90
def Layout.second (l : Layout) := l.kernel.highStack - 0xb0
def Layout.third (l : Layout) := l.kernel.highStack - 0x390

structure Placement (l : Layout) : Prop where
  boot : Call.Placed bootCall l.caller l.startKernel
  start : Call.Placed startCall (l.startKernel + 4) l.ostdInit
  init : Call.Placed initCall (l.ostdInit + 10) l.extensionInit
  first : readable (startFrame.rows l.startKernel) = true
  second : readable (initFrame.rows l.ostdInit) = true
  third : readable (extFrame.rows l.extensionInit) = true
  firstEnd : startFrame.exitPC l.startKernel = l.startKernel + 4
  secondEnd : initFrame.exitPC l.ostdInit = l.ostdInit + 10
  thirdEnd : extFrame.exitPC l.extensionInit = l.extensionInit + 0x38
  firstStack : Copy.Range l.first 0x10
  secondStack : Copy.Range l.second 0x20
  thirdStack : Copy.Range l.third 0x2e0

theorem placed : Placement linked := by
  constructor
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  all_goals decide +kernel

end M0.KernelInit
