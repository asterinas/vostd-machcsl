import M0.Runtime.Geometry.Restore

/-! Input and output for the last nine blocks of the ISA initializer. -/

namespace M0.Runtime.Reloc.IsaExit
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.View M0.Runtime.Geometry M0.Runtime.Allocation M0.Runtime.Report
open M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def pc := rv_pc% KA.extensionInit [610]
def temp := KA.highPA (KernelInit.frameSP - 8)
def payload := KA.highPA KA.isaExtensions
def saved := KA.highPA (KernelInit.frameSP + 0x2d8)
def lo := initStackPA + 0x3cf0
def hi := initStackPA + 0x3cf8

def Stable (a : PAddr) (n : Nat) := M0.apart temp 8 a n ∧ M0.apart payload 20 a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Source (b : BootConfig) (s : State) : Prop where
  space : Space b s.mem
  stack : View.available s.mem ⟨initStackPA.toNat,initStackSize⟩
  sp : s.regs.get 2 = KernelInit.frameSP
  gp : bootGP s.regs
  level : Word s.mem Logger.logPA 1 0
  flag : Word s.mem KernelInit.Isa.flagPA 4 0
  ra : Word s.mem saved 8 Allocator.callPC

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  sp : t.regs.get 2 = KernelInit.linked.second
  gp : bootGP t.regs
  flag : Word t.mem KernelInit.Isa.flagPA 4 2
  shape : t.mem.map area = m.map area
  space : Space b t.mem
  keep : ∀ {a n v}, Word m a n v → Stable a n → Word t.mem a n v
  low : ∀ {x}, Word m lo 8 x → Word t.mem payload 8 x
  high : ∀ {x}, Word m hi 8 x → Word t.mem (payload+8) 8 x

end M0.Runtime.Reloc.IsaExit
