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
    [save 0x10 (rv_row% KA.initSnapshot [(rv_pc% KA.startKernel [1])]) 1 0x8]
  decoded := rfl
  immediate := by decide +kernel

def initFrame : Frame 0x20 where
  adjust := rv_row% KA.initSnapshot [KA.ostdInit]
  saves :=
    [save 0x20 (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [1])]) 1 0x18,
     save 0x20 (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [2])]) 8 0x10,
     save 0x20 (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [3])]) 9 0x8]
  decoded := rfl
  immediate := by decide +kernel

def extFrame : Frame 0x2e0 where
  adjust := rv_row% KA.initSnapshot [KA.extensionInit]
  saves :=
    [save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [1])]) 1 0x2d8,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [2])]) 8 0x2d0,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [3])]) 9 0x2c8,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [4])]) 18 0x2c0,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [5])]) 19 0x2b8,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [6])]) 20 0x2b0,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [7])]) 21 0x2a8,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [8])]) 22 0x2a0,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [9])]) 23 0x298,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [10])]) 24 0x290,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [11])]) 25 0x288,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [12])]) 26 0x280,
     save 0x2e0 (rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [13])]) 27 0x278]
  decoded := rfl
  immediate := by decide +kernel

def bootCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [(rv_pc% KA.riscv_boot [123])],
   rv_row% KA.initSnapshot [(rv_pc% KA.riscv_boot [124])]⟩

theorem bootCall_valid : Call.Valid bootCall := ⟨rfl,rfl,rfl,rfl⟩

def startCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [(rv_pc% KA.startKernel [2])],
   rv_row% KA.initSnapshot [(rv_pc% KA.startKernel [3])]⟩

theorem startCall_valid : Call.Valid startCall := ⟨rfl,rfl,rfl,rfl⟩

def initCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [4])],
   rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [5])]⟩

theorem initCall_valid : Call.Valid initCall := ⟨rfl,rfl,rfl,rfl⟩

def cpusCall : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [28])],
   rv_row% KA.initSnapshot [(rv_pc% KA.extensionInit [29])]⟩

theorem cpusCall_valid : Call.Valid cpusCall := ⟨rfl,rfl,rfl,rfl⟩

structure Layout where
  kernel : KernelLayout
  startKernel : Addr
  ostdInit : Addr
  extensionInit : Addr

def linked : Layout := ⟨KA.linked, KA.startKernel, KA.ostdInit, KA.extensionInit⟩

/-- Keep the selected instruction within its function when relocating
the four code bases. Placement checks every decoded call and frame exit. -/
private def rebase (base symbol pc : Addr) := base + (pc - symbol)

def Layout.caller (l : Layout) :=
  rebase l.kernel.riscvBoot KA.riscv_boot (rv_pc% KA.riscv_boot [123])
def Layout.startCallPC (l : Layout) :=
  rebase l.startKernel KA.startKernel (rv_pc% KA.startKernel [2])
def Layout.extCall (l : Layout) :=
  rebase l.ostdInit KA.ostdInit (rv_pc% KA.ostdInit [4])
def Layout.prologueEnd (l : Layout) :=
  rebase l.extensionInit KA.extensionInit (rv_pc% KA.extensionInit [14])
def Layout.first (l : Layout) := l.kernel.highStack - 0x90
def Layout.second (l : Layout) := l.kernel.highStack - 0xb0
def Layout.third (l : Layout) := l.kernel.highStack - 0x390

structure Placement (l : Layout) : Prop where
  boot : Call.Placed bootCall l.caller l.startKernel
  start : Call.Placed startCall l.startCallPC l.ostdInit
  init : Call.Placed initCall l.extCall l.extensionInit
  first : readable (startFrame.rows l.startKernel) = true
  second : readable (initFrame.rows l.ostdInit) = true
  third : readable (extFrame.rows l.extensionInit) = true
  firstEnd : startFrame.exitPC l.startKernel = l.startCallPC
  secondEnd : initFrame.exitPC l.ostdInit = l.extCall
  thirdEnd : extFrame.exitPC l.extensionInit = l.prologueEnd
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
