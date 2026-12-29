import M0.DeviceTree.ISA.Scan
import M0.DeviceTree.Node.Utf8

/-! Intersect the new ISA words with the running intersection. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Isa

def nextPC := rv_pc% KA.extensionInit [63]
def bump := rv_pc% KA.extensionInit [604]
def headPC := rv_pc% KA.extensionInit [318]

def slot (st : Bytes) (i : Nat) := read st (off + i) 8

def low (st : Bytes) := slot st 0x40 &&& slot st 0x68
def high (st : Bytes) := slot st 0x18 &&& slot st 0x70

def folded (st : Bytes) (r : RegMap) :=
  let t := write st (off+0x1d8) 8 (r.get 21)
  let t := write t (off+0x1f8) 8 (r.get 18)
  let t := write t (off+0x68) 8 (low st)
  let t := write t (off+0x80) 8 (low st)
  let t := write t (off+0x70) 8 (high st)
  write t (off+0x88) 8 (high st)

def masks (r : RegMap) (st : Bytes) :=
  let q := (r.set 25 (slot st 0x18)).set 19 (slot st 0x40)
  let q := ((q.set 10 (slot st 0x70)).set 10 (high st)).set 11 (slot st 0x68)
  (q.set 11 (low st)).set 10 (slot st 0xd0)

variable {r : RegMap} {st : Bytes} {m : Memory}

theorem found (c : Node.Context) (sp : r.get 2 = KernelInit.frameSP)
    (present : slot st 0x118 ≠ 0) :
    program.run c.bank headPC (Stack.frame r st m) 1 =
      some (entry,Stack.frame (r.set 10 (slot st 0x118)) st m) := by
  have addr : effective r 2 0x118 = KernelInit.frameSP + 0x118 := by
    unfold effective
    rw [sp]
    rfl
  change program.run _ _ (Node.frame _ _ _) 1 = _
  rw [Node.one Blocks.extensionInit_at318]
  simp only [Node.sites,Blocks.extensionInit_at318,Replay.basic,Option.getD_some]
  rw [Node.stackLoad c .ld 10 2 0x118 (KernelInit.frameSP+0x118) (rv_pc% KA.extensionInit [319])
    (off+0x118) addr,Node.branch .BEQ 10 0 0x1e false entry ?_]
  · rfl
  exact beq_eq_false_iff_ne.mpr (show slot st 0x118 ≠ 0 from present)

theorem merge (c : Node.Context) (sp : r.get 2 = KernelInit.frameSP)
    (more : slot st 0xd0 ≠ 0) :
    program.run c.bank exitPC (Stack.frame r st m) 1 =
      some (bump,Stack.frame (masks r st) (folded st r) m) := by
  change program.run _ _ (Node.frame _ _ _) 1 = _
  rw [← set_known _ _ _ sp,Node.one Blocks.extensionInit_at590]
  simp only [Node.sites,Blocks.extensionInit_at590,Replay.basic,Option.getD_some]
  rw [Node.stackStore c .sd 2 21 0x1d8 (KernelInit.frameSP+0x1d8) (rv_pc% KA.extensionInit [591]) (off+0x1d8),
    Node.stackStore c .sd 2 18 0x1f8 (KernelInit.frameSP+0x1f8) (rv_pc% KA.extensionInit [592]) (off+0x1f8),
    Node.stackLoad c .ld 25 2 0x18 (KernelInit.frameSP+0x18) (rv_pc% KA.extensionInit [593]) (off+0x18),
    Node.stackLoad c .ld 19 2 0x40 (KernelInit.frameSP+0x40) (rv_pc% KA.extensionInit [594]) (off+0x40),
    Node.stackLoad c .ld 10 2 0x70 (KernelInit.frameSP+0x70) (rv_pc% KA.extensionInit [595]) (off+0x70),
    Node.core (rv_pc% KA.extensionInit [596]) 10 (applyWord (· &&& ·) (slot st 0x18) (slot st 0x70)),
    Node.stackLoad c .ld 11 2 0x68 (KernelInit.frameSP+0x68) (rv_pc% KA.extensionInit [597]) (off+0x68),
    Node.core (rv_pc% KA.extensionInit [598]) 11 (applyWord (· &&& ·) (slot st 0x40) (slot st 0x68)),
    Node.stackStore c .sd 2 11 0x68 (KernelInit.frameSP+0x68) (rv_pc% KA.extensionInit [599]) (off+0x68),
    Node.stackStore c .sd 2 11 0x80 (KernelInit.frameSP+0x80) (rv_pc% KA.extensionInit [600]) (off+0x80),
    Node.stackStore c .sd 2 10 0x70 (KernelInit.frameSP+0x70) (rv_pc% KA.extensionInit [601]) (off+0x70),
    Node.stackStore c .sd 2 10 0x88 (KernelInit.frameSP+0x88) (rv_pc% KA.extensionInit [602]) (off+0x88),
    Node.stackLoad c .ld 10 2 0xd0 (KernelInit.frameSP+0xd0) (rv_pc% KA.extensionInit [603]) (off+0xd0),
    Node.branch .BEQ 10 0 0x12 false bump ?_]
  · simp only [applyWord_eq]
    kernel_rfl
  change (slot st 0xd0 == 0) = false
  exact beq_eq_false_iff_ne.mpr more

def incremented (r : RegMap) (st : Bytes) :=
  let q := ((r.set 10 0).set 10 0).set 11 (slot st 0x78)
  q.set 11 (slot st 0x78 + 1)

def inc (st : Bytes) := write st (off+0x78) 8 (slot st 0x78 + 1)

theorem increment (c : Node.Context) (sp : r.get 2 = KernelInit.frameSP)
    (active : read st (off+0x110) 1 = 0) :
    program.run c.bank bump (Stack.frame r st m) 1 =
      some (nextPC,Stack.frame (incremented r st) (inc st) m) := by
  change program.run _ _ (Node.frame _ _ _) 1 = _
  rw [← set_known _ _ _ sp,Node.one Blocks.extensionInit_at604]
  simp only [Node.sites,Blocks.extensionInit_at604,Replay.basic,Option.getD_some]
  change read st (off+0x110) Load.lbu.width = 0 at active
  rw [Node.stackLoad c .lbu 10 2 0x110 (KernelInit.frameSP+0x110) (rv_pc% KA.extensionInit [605]) (off+0x110),
    active,Node.core (rv_pc% KA.extensionInit [606]) 10 0,
    Node.stackLoad c .ld 11 2 0x78 (KernelInit.frameSP+0x78) (rv_pc% KA.extensionInit [607]) (off+0x78),
    Node.core (rv_pc% KA.extensionInit [608]) 11 (applyWord (· + ·) (slot st 0x78) 1),
    Node.stackStore c .sd 2 11 0x78 (KernelInit.frameSP+0x78) (rv_pc% KA.extensionInit [609]) (off+0x78),
    applyWord_eq]
  kernel_rfl

end Isa

end M0.Runtime.Reloc
