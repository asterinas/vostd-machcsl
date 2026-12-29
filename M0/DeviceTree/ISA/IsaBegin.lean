import M0.DeviceTree.ISA.IsaBeginSeed
import M0.DeviceTree.Memory.Regions

/-! Two linked blocks from ISA initialization to Fdt::cpus. The
available stack for the masks follows from the shape of the boot
memory. The sixteen mask bytes precede the frame used by the later
processor-count pass. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaBegin
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable {b : BootConfig} {s : State}

theorem fromRegisters (p : Plan b allowHigh) (space : Space b s.mem)
    (stack : s.regs.get 2 = KernelInit.linked.second) (link : s.regs.get 1 = (rv_pc% KA.ostdInit [6]))
    (gp : bootGP s.regs)
    (status : Word s.mem oncePA 4 2) (a : Has s.mem lo 8) (z : Has s.mem hi 8) :
    ∃ t, program.run b.ram KA.extensionInit s 2 = some (KA.cpus,t) ∧ Result s t := by
  obtain ⟨u,step,w,ret⟩ := save p space stack link
  obtain ⟨t,check,call,writes,x,y⟩ := enter p s.regs (w.has a) (w.has z)
    (w.keep (Log.byte space.sep status) (by decide +kernel))
  have path := first (step.trans check) (first (k := 0) call rfl)
  refine ⟨_,path,rfl,rfl,rfl,rfl,gp,x,y,writes.keep ret (by decide +kernel),
    runShape path,?_,?_⟩
  · intro q n v h hq
    exact writes.keep (w.keep h (.inl (Nat.le_trans (by decide +kernel) hq)))
      (.inl (Nat.le_trans (by decide +kernel) hq))
  exact fun h masks regs => writes.keep (w.keep h regs) masks

theorem beginFrom (p : Plan b allowHigh) (space : Space b s.mem) (report : Input.PublishedRegions b s)
    (status : Word s.mem oncePA 4 2) (a : Has s.mem lo 8) (z : Has s.mem hi 8) :
    ∃ t, program.run b.ram KA.extensionInit s 2 = some (KA.cpus,t) ∧ Result s t :=
  fromRegisters p space report.stack report.link report.gp status a z

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {n : Nat}

theorem slots (h : i.AtExtension img n s) : Has s.mem lo 8 ∧ Has s.mem hi 8 := by
  have stack : View.available s.mem ⟨initStackPA.toNat,initStackSize⟩ := by
    unfold View.available
    rw [runShape h.reached,i.commonStart_eq img 0]
    refine ⟨⟨initStackPA.toNat,initStackSize⟩,?_,Nat.le_refl _,Nat.le_refl _⟩
    exact List.mem_of_getElem? (i := 0) rfl
  constructor <;> apply hasInside stack <;> unfold View.Interval.inside <;> decide +kernel

/-- The two actual steps, including all thirteen saved registers and
the byte load from the global FDT publication word. -/
theorem run (p : Plan i.config allowHigh) (h : i.AtExtension img n s) (status : Word s.mem oncePA 4 2) :
    ∃ t, program.run i.config.ram KA.extensionInit s 2 = some (KA.cpus,t) ∧ Result s t :=
  beginFrom p h.space h.report status (slots h).1 (slots h).2

end M0.Runtime.Reloc.IsaBegin
