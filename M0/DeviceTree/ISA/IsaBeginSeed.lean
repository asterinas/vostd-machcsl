import M0.DeviceTree.ISA.IsaBeginFrame

/-! Initialize the low and high extension masks, acquire the global
device-tree publication byte and enter Fdt::cpus. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaBegin
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

def lo := initStackPA+0x3cf0
def hi := initStackPA+0x3cf8

def regs (r : RegMap) :=
  let r := ((pushed r).set 10 0xfffffffffc211000).set 11 0xffffffffffffffff
  (r.set 10 0xfffffffffc2111ad).set 11 0x3ffffffffff

def flagRegs (r : RegMap) := (regs r).set 10 (PcRel.upper (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38))
def checked (r : RegMap) := ((flagRegs r).set 10 2).set 11 2

def args (r : RegMap) :=
  let u := ((checked r).set 11 (PcRel.upper (rv_pc% KA.extensionInit [25]) KA.deviceTree)).set 11 KA.deviceTree
  let u := (u.set 10 (Runtime.Stack.addr 0x3d00)).set 1 (PcRel.upper (rv_pc% KA.extensionInit [28]) KA.cpus)
  u.set 1 (rv_pc% KA.extensionInit [30])

variable {b : BootConfig} {m : Memory}

private theorem masks (p : Plan b allowHigh) (r : RegMap) (a : Has m lo 8) (z : Has m hi 8) :
    ∃ t, suffixRun extensionInit_at0 14 b.ram ((rv_pc% KA.extensionInit [14]),⟨pushed r,m⟩) =
      suffixRun extensionInit_at0 20 b.ram ((rv_pc% KA.extensionInit [20]),⟨regs r,t⟩) ∧
      Writes m t lo 16 ∧ Word t lo 8 0xfffffffffc2111ad ∧ Word t hi 8 0x3ffffffffff := by
  have first : suffixRun extensionInit_at0 14 b.ram ((rv_pc% KA.extensionInit [14]),⟨pushed r,m⟩) =
      (Act.run (rv_pc% KA.extensionInit [18]) (rv_pc% KA.extensionInit [19]) ⟨regs r,m⟩
        (.store .sd 2 10 0x80) b.ram).bind (suffixRun extensionInit_at0 19 b.ram) := by kernel_rfl
  have second (t : Memory) : suffixRun extensionInit_at0 19 b.ram ((rv_pc% KA.extensionInit [19]),⟨regs r,t⟩) =
      (Act.run (rv_pc% KA.extensionInit [19]) (rv_pc% KA.extensionInit [20]) ⟨regs r,t⟩
        (.store .sd 2 11 0x88) b.ram).bind (suffixRun extensionInit_at0 20 b.ram) := by kernel_rfl
  have w := Writes.store m lo 8 0xfffffffffc2111ad
  have u := Writes.store (put lo 8 0xfffffffffc2111ad m) hi 8 0x3ffffffffff
  refine ⟨_,?_,(w.widen (Nat.le_refl _) (by omega)).trans
    (u.widen (by decide +kernel) (by decide +kernel)),
    u.keep (same a _) (by decide +kernel),same (w.has z) _⟩
  rw [first,store (op := .sd) (r := regs r) (rs := 2) (rt := 10) (k := 0x80)
      (va := sp+0x80) (a := lo) rfl rfl (p.legal _ 8) a,Option.bind_some,
    show put lo Store.sd.width (Store.sd.value ((regs r).get 10)) m =
      put lo 8 0xfffffffffc2111ad m by rfl,second,
    store (op := .sd) (r := regs r) (rs := 2) (rt := 11) (k := 0x88)
      (va := sp+0x88) (a := hi) rfl rfl (p.legal _ 8) (w.has z),Option.bind_some]
  rfl

private theorem flag (p : Plan b allowHigh) (r : RegMap) (h : Word m oncePA 1 2) :
    suffixRun extensionInit_at0 20 b.ram ((rv_pc% KA.extensionInit [20]),⟨regs r,m⟩) =
      some ((rv_pc% KA.extensionInit [25]),⟨checked r,m⟩) := by
  have eq : suffixRun extensionInit_at0 20 b.ram ((rv_pc% KA.extensionInit [20]),⟨regs r,m⟩) =
      (Act.run (rv_pc% KA.extensionInit [21]) (rv_pc% KA.extensionInit [22]) ⟨flagRegs r,m⟩
        (.load .lb 10 10 ((PcRel.lo12 (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38)))) b.ram).bind (suffixRun extensionInit_at0 22 b.ram) := by kernel_rfl
  have addr : (flagRegs r).get 10 + BitVec.signExtend 64 ((PcRel.lo12 (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38))) = KA.deviceTree+0x38 := by
    change PcRel.upper (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38)+BitVec.signExtend 64 ((PcRel.lo12 (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38))) = KA.deviceTree+0x38
    decide +kernel
  rw [eq,load (op := .lb) (r := flagRegs r) (d := 10) (rs := 10) (k := (PcRel.lo12 (rv_pc% KA.extensionInit [20]) (KA.deviceTree+0x38)))
    (va := KA.deviceTree+0x38) (a := oncePA) addr (by decide +kernel)
    (p.legal (KA.deviceTree+0x38) 1) h (by decide),Option.bind_some]
  rfl

theorem enter (p : Plan b allowHigh) (r : RegMap) (a : Has m lo 8) (z : Has m hi 8)
    (h : Word m oncePA 1 2) :
    ∃ t, suffixRun extensionInit_at0 14 b.ram ((rv_pc% KA.extensionInit [14]),⟨pushed r,m⟩) =
      some ((rv_pc% KA.extensionInit [25]),⟨checked r,t⟩) ∧
      program.step b.ram (rv_pc% KA.extensionInit [25]) ⟨checked r,t⟩ = some (KA.cpus,⟨args r,t⟩) ∧
      Writes m t lo 16 ∧ Word t lo 8 0xfffffffffc2111ad ∧ Word t hi 8 0x3ffffffffff := by
  obtain ⟨t,exec,w,u,v⟩ := masks p r a z
  refine ⟨t,exec.trans (flag p r (w.keep h (by decide +kernel))),?_,w,u,v⟩
  kernel_rfl

end M0.Runtime.Reloc.IsaBegin
