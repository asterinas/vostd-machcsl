import M0.Runtime.Late.Probe.Link
import M0.Code.LateImage

/-! Instantiate the byte probe at the three sites between the return of
activate_kernel_page_table and the call to arch::late_init_on_bsp.
Each status address is relative to its ELF object. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

def rcu : Site where
  pc := KernelResume.backPC
  flag := KA.rcuMonitor + 120
  slow := rv_pc% KA.ostdInit [135]
  high := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [79]]
  load := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [80]]
  literal := some (rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [81]])
  fence := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [82]]
  test := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [83]]

def early : Site where
  pc := rv_pc% KA.ostdInit [84]
  flag := KA.earlyInfo + 12400
  slow := rv_pc% KA.ostdInit [140]
  high := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [84]]
  load := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [85]]
  literal := none
  fence := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [86]]
  test := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [87]]

def info : Site where
  pc := rv_pc% KA.ostdInit [88]
  flag := KA.bootInfo + 128
  slow := rv_pc% KA.ostdInit [144]
  high := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [88]]
  load := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [89]]
  literal := some (rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [90]])
  fence := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [91]]
  test := rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [92]]

def callPC := rv_pc% KA.ostdInit [93]
def allRows := rcu.rows ++ (early.rows ++ info.rows)

theorem placed (pc : PAddr)
    (bounds : kernelWindow.contains (phys pc) 4 ∧ pc.toNat % 2 = 0 ∧
      (phys pc).toNat % 4 = pc.toNat % 4 ∧
      KernelFields.containsVA pc ∧ KernelFields.containsVA (pc+2) ∧
      phys (pc+2) = phys pc + 2 := by decide +kernel) : Fetch pc :=
  ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2⟩

theorem rcuLinked : Linked rcu := by
  refine ⟨rfl,rfl,by decide +kernel,?_,rfl,rfl,by decide +kernel,by decide +kernel,
    by constructor <;> decide +kernel,by decide +kernel,placed _,placed _,fun _ => placed _,placed _,placed _⟩
  intro i eq
  cases eq
  rfl

theorem earlyLinked : Linked early := by
  refine ⟨rfl,rfl,by decide +kernel,?_,rfl,rfl,by decide +kernel,by decide +kernel,
    by constructor <;> decide +kernel,by decide +kernel,placed _,placed _,?_,placed _,placed _⟩
  · intro _ eq
    cases eq
  intro impossible
  cases impossible

theorem infoLinked : Linked info := by
  refine ⟨rfl,rfl,by decide +kernel,?_,rfl,rfl,by decide +kernel,by decide +kernel,
    by constructor <;> decide +kernel,by decide +kernel,placed _,placed _,fun _ => placed _,placed _,placed _⟩
  intro i eq
  cases eq
  rfl

end M0.Runtime.Late.Probe
