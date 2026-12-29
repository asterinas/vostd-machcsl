import M0.DeviceTree.Node.CpuEnter
import M0.DeviceTree.Node.Utf8

/-! The kernel finds "/cpus" using the same node search as "/chosen".
Recover the exact structure pointer and length from the physical
descriptor and retain the processor counter's protected stack area. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Node.Cpus
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Allocation.Processors M0.Runtime.Report
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def atBase (r : RegMap) (pa : PAddr) (dt : File) :=
  let r := ((loaded r dt).set 18 5).set 9 (Stack.addr 0x3c80)
  (r.set 21 (Rust.linearVA pa)).set 21 (Name.location pa (Fdt.word dt 8))

def bootRegs (r : RegMap) (pa : PAddr) (dt : File) :=
  let r := ((atBase r pa dt).set 11 (Stack.addr 0x3bc0)).set 12 path
  let r := (r.set 14 KA.deviceTree).set 15 0
  (r.set 1 ((rv_pc% KA.findNode [25]) + 0x1000)).set 1 (rv_pc% KA.findNode [27])

def slice (st : Bytes) (pa : PAddr) (dt : File) :=
  write (write st 0x3bc0 8 (Name.location pa (Fdt.word dt 8))) 0x3bc8 8 (Name.index (Fdt.word dt 36))

def savedStack (r : RegMap) (st : Bytes) (pa : PAddr) (dt : File) :=
  slice (spillFind r (spill r st)) pa dt

theorem invoke (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    {b : BootConfig} {dt : File} {pa : PAddr} (hb : c.bank = b.ram)
    (data : Fields b (memory st m) pa dt) :
    program.run c.bank (rv_pc% KA.findNode [15]) (frame (loaded r dt) st m) 1 =
      some (KA.nodeFind, frame (bootRegs r pa dt) (slice st pa dt) m) := by
  have base := data.tree.base
  rw [← hb] at base
  unfold memory at base
  have e : effective (atBase r pa dt) 2 0 = Stack.addr 0x3bc0 := by
    change Stack.addr 0x3bc0 + BitVec.signExtend 64 (0#12) = _
    decide +kernel
  have f : effective (atBase r pa dt) 2 8 = Stack.addr 0x3bc8 := by
    change Stack.addr 0x3bc0 + BitVec.signExtend 64 (8#12) = _
    decide +kernel
  rw [one Blocks.findNode_at15]
  simp only [sites, Blocks.findNode_at15, basic, Option.getD_some]
  rw [core (rv_pc% KA.findNode [16]) 18 5, core (rv_pc% KA.findNode [17]) 9 (Stack.addr 0x3c80)]
  erw [Name.fieldLoad .ld 21 8 0 (rv_pc% KA.findNode [18]) base]
  simp only [Load.extend]
  rw [Runtime.Stack.core (rv_pc% KA.findNode [19]) 21
        (applyWord (· + ·) (Rust.linearVA pa) (Name.index (Fdt.word dt 8))), applyWord_eq]
  change Early.run _ (frame (atBase r pa dt) st m) _ _ = _
  rw [stackStore c .sd 2 21 0 (Stack.addr 0x3bc0) (rv_pc% KA.findNode [20]) 0x3bc0 e,
      stackStore c .sd 2 20 8 (Stack.addr 0x3bc8) (rv_pc% KA.findNode [21]) 0x3bc8 f]
  rfl

private theorem write_below (s : Bytes) (off : Nat) (v : PAddr) (j : Nat)
    (h : off+8 ≤ j) : write s off 8 v j = s j := by
  rw [write, ite_eq_right (by omega)]

theorem safe (r : RegMap) (st : Bytes) (pa : PAddr) (dt : File) (m : Memory) :
    Protected (memory st m) (memory (savedStack r st pa dt) m) := by
  intro a n v w lo
  apply protect _ w
  · exact Nat.le_trans (show initStackPA.toNat + 0x3d20 ≤ Processors.base.toNat by decide +kernel) lo
  intro j hj
  simp (disch := omega) only [savedStack, slice, spillFind, spill, write_below]

structure Started (b : BootConfig) (pa : PAddr) (dt : File) (t : State) : Prop where
  sp : t.regs.get 2 = Stack.addr 0x3bc0
  gp : bootGP t.regs
  link : t.regs.get 1 = (rv_pc% KA.findNode [27])
  out : t.regs.get 10 = Stack.addr 0x3c80
  view : t.regs.get 11 = Stack.addr 0x3bc0
  key : t.regs.get 12 = path
  len : t.regs.get 13 = 5
  tree : t.regs.get 14 = KA.deviceTree
  start : t.regs.get 15 = 0
  frame : ∃ st m, t.mem = memory st m ∧
    read st 0x3bc0 8 = Name.location pa (Fdt.word dt 8) ∧
    read st 0x3bc8 8 = Name.index (Fdt.word dt 36)
  globals : Descriptor t.mem pa dt
  held : Held b t.mem

theorem search {b : BootConfig} (p : Plan b allowHigh) {s : State} {pa : PAddr} {dt : File}
    (h : AtCpus b s) (shape : ∃ st m, s.mem = memory st m)
    (data : Descriptor s.mem pa dt) (bound : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size)
    (small : dt.size < 2^64) :
    ∃ t, program.run b.ram KA.cpus s 3 = some (KA.nodeFind,t) ∧
      Started b pa dt t ∧ Protected s.mem t.mem := by
  obtain ⟨r,mem⟩ := s
  obtain ⟨st,m,eq⟩ := shape
  change mem = _ at eq
  subst mem
  let c := context p
  have arg : args r = r := by
    have sp : r.get 2 = Stack.addr 0x3d20 := h.stack
    have out : r.get 10 = Stack.addr 0x3d28 := h.out
    have tree : r.get 11 = KA.deviceTree := h.tree
    simp only [args, set_known r _ _ sp, set_known r _ _ out, set_known r _ _ tree]
  have a := enter c r st m
  rw [arg] at a
  have d := fields p (descriptor (s := st) (m := m) data (spillFind r (spill r st)))
  have f := check c r (spill r st) m rfl d bound small
  have g := invoke c r (spillFind r (spill r st)) m rfl d
  have run := Program.chain (Program.chain a f) g
  have held : Protected (memory st m) (memory (savedStack r st pa dt) m) := safe r st pa dt m
  refine ⟨_,run,?_,held⟩
  refine ⟨rfl,h.gp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,h.data.keep (runShape run) held⟩
  · refine ⟨savedStack r st pa dt,m,rfl,?_,?_⟩
    all_goals simp (disch := decide +kernel) only [savedStack,slice,read_other,read_write]
  exact descriptor (s := st) (m := m) data (savedStack r st pa dt)

end M0.Runtime.Node.Cpus
