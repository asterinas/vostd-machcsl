import M0.Layout.FdtKeys
import M0.DeviceTree.Node.CpuSource
import M0.DeviceTree.Node.Lookup

/-! Enter the FDT search for "/cpus". The first block saves the
enumerator frame, followed by a pair of blocks loading the structure
descriptor from the published device tree. -/

namespace M0.Runtime.Node.Cpus
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.PostFdt

set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

def path := FdtKeys.cpus

def args (r : RegMap) :=
  ((r.set 2 (Stack.addr 0x3d20)).set 10 (Stack.addr 0x3d28)).set 11 KA.deviceTree

def push (r : RegMap) := (args r).set 2 (Stack.addr 0x3c80)

def spill (r : RegMap) (st : Bytes) :=
  let st := write st 0x3d18 8 ((push r).get 1)
  let st := write st 0x3d10 8 ((push r).get 8)
  let st := write st 0x3d08 8 ((push r).get 9)
  let st := write st 0x3d00 8 ((push r).get 18)
  let st := write st 0x3cf8 8 ((push r).get 19)
  let st := write st 0x3cf0 8 ((push r).get 20)
  write st 0x3ce8 8 ((push r).get 21)

def findRegs (r : RegMap) :=
  let r := ((push r).set 8 (Stack.addr 0x3d28)).set 12 (PcRel.upper (KA.cpus + 0x12) path)
  let r := ((r.set 12 path).set 10 (Stack.addr 0x3c80)).set 13 5
  (r.set 1 (KA.cpus + 0x1e)).set 1 (KA.cpus + 0x26)

private theorem atSlot (r : RegMap) (k : BitVec 12) (off sp : Nat)
    (h : r.get 2 = Stack.addr sp)
    (eq : Stack.addr sp + BitVec.signExtend 64 k = Stack.addr off := by decide +kernel) :
    effective r 2 k = Stack.addr off := by rw [effective, h, eq]

theorem enter (c : Context) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run c.bank KA.cpus (frame (args r) st m) 1 =
      some (KA.findNode, frame (findRegs r) (spill r st) m) := by
  rw [one Blocks.b398]
  simp only [sites, Blocks.b398, basic, Option.getD_some]
  rw [core (KA.cpus + 2) 2 (Stack.addr 0x3c80)]
  change Early.run _ (frame (push r) _ m) _ _ = _
  rw [stackStore c .sd 2 1 0x98 (Stack.addr 0x3d18) (KA.cpus + 0x4) 0x3d18
        (atSlot (push r) 0x98 0x3d18 0x3c80 rfl),
      stackStore c .sd 2 8 0x90 (Stack.addr 0x3d10) (KA.cpus + 0x6) 0x3d10
        (atSlot (push r) 0x90 0x3d10 0x3c80 rfl),
      stackStore c .sd 2 9 0x88 (Stack.addr 0x3d08) (KA.cpus + 0x8) 0x3d08
        (atSlot (push r) 0x88 0x3d08 0x3c80 rfl),
      stackStore c .sd 2 18 0x80 (Stack.addr 0x3d00) (KA.cpus + 0xa) 0x3d00
        (atSlot (push r) 0x80 0x3d00 0x3c80 rfl),
      stackStore c .sd 2 19 0x78 (Stack.addr 0x3cf8) (KA.cpus + 0xc) 0x3cf8
        (atSlot (push r) 0x78 0x3cf8 0x3c80 rfl),
      stackStore c .sd 2 20 0x70 (Stack.addr 0x3cf0) (KA.cpus + 0xe) 0x3cf0
        (atSlot (push r) 0x70 0x3cf0 0x3c80 rfl),
      stackStore c .sd 2 21 0x68 (Stack.addr 0x3ce8) (KA.cpus + 0x10) 0x3ce8
        (atSlot (push r) 0x68 0x3ce8 0x3c80 rfl)]
  rfl

def pushFind (r : RegMap) := (findRegs r).set 2 (Stack.addr 0x3bc0)

def spillFind (r : RegMap) (st : Bytes) :=
  let st := write st 0x3c78 8 ((pushFind r).get 1)
  let st := write st 0x3c70 8 ((pushFind r).get 8)
  let st := write st 0x3c68 8 ((pushFind r).get 9)
  let st := write st 0x3c60 8 ((pushFind r).get 18)
  let st := write st 0x3c58 8 ((pushFind r).get 19)
  let st := write st 0x3c50 8 ((pushFind r).get 20)
  write st 0x3c48 8 ((pushFind r).get 21)

def loaded (r : RegMap) (dt : File) :=
  let r := ((pushFind r).set 19 path).set 8 KA.deviceTree
  let r := (r.set 14 (Name.index (Fdt.word dt 8))).set 20 (Name.index (Fdt.word dt 36))
  (r.set 12 (Name.index dt.size)).set 11 (Name.index (Fdt.word dt 36) + Name.index (Fdt.word dt 8))

private theorem zext (dt : File) (j : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt (4*j))) = Name.index (Fdt.word dt (4*j)) := by
  rw [← headerWord]
  apply BitVec.eq_of_toNat_eq
  simp [Name.index]

theorem check (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    {b : BootConfig} {dt : File} {pa : PAddr} (hb : c.bank = b.ram)
    (data : Fields b (memory (spillFind r st) m) pa dt)
    (bound : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size) (small : dt.size < 2^64) :
    program.run c.bank KA.findNode (frame (findRegs r) st m) 1 =
      some (KA.findNode + 0x26, frame (loaded r dt) (spillFind r st) m) := by
  have start := data.start
  have len := data.len
  have total := data.tree.size
  rw [← hb] at start len total
  unfold memory at start len total
  have a : BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt 8)) = Name.index (Fdt.word dt 8) :=
    zext dt 2
  have d : BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt 36)) = Name.index (Fdt.word dt 36) :=
    zext dt 9
  have cond : bcond .BLTU ((loaded r dt).get 12) ((loaded r dt).get 11) = false := by
    change bcond .BLTU (Name.index dt.size) (Name.index (Fdt.word dt 36) + Name.index (Fdt.word dt 8)) = false
    simp [Name.index, bcond, BitVec.ult]
    omega
  rw [one Blocks.b413]
  simp only [sites, Blocks.b413, basic, Option.getD_some]
  rw [core (KA.findNode + 2) 2 (Stack.addr 0x3bc0)]
  change Early.run _ (frame (pushFind r) _ m) _ _ = _
  rw [stackStore c .sd 2 1 0xb8 (Stack.addr 0x3c78) (KA.findNode + 0x4) 0x3c78
        (atSlot (pushFind r) 0xb8 0x3c78 0x3bc0 rfl),
      stackStore c .sd 2 8 0xb0 (Stack.addr 0x3c70) (KA.findNode + 0x6) 0x3c70
        (atSlot (pushFind r) 0xb0 0x3c70 0x3bc0 rfl),
      stackStore c .sd 2 9 0xa8 (Stack.addr 0x3c68) (KA.findNode + 0x8) 0x3c68
        (atSlot (pushFind r) 0xa8 0x3c68 0x3bc0 rfl),
      stackStore c .sd 2 18 0xa0 (Stack.addr 0x3c60) (KA.findNode + 0xa) 0x3c60
        (atSlot (pushFind r) 0xa0 0x3c60 0x3bc0 rfl),
      stackStore c .sd 2 19 0x98 (Stack.addr 0x3c58) (KA.findNode + 0xc) 0x3c58
        (atSlot (pushFind r) 0x98 0x3c58 0x3bc0 rfl),
      stackStore c .sd 2 20 0x90 (Stack.addr 0x3c50) (KA.findNode + 0xe) 0x3c50
        (atSlot (pushFind r) 0x90 0x3c50 0x3bc0 rfl),
      stackStore c .sd 2 21 0x88 (Stack.addr 0x3c48) (KA.findNode + 0x10) 0x3c48
        (atSlot (pushFind r) 0x88 0x3c48 0x3bc0 rfl)]
  change Early.run _ (frame _ (spillFind r st) m) _ _ = _
  rw [core (KA.findNode + 0x12) 19 path, core (KA.findNode + 0x14) 8 KA.deviceTree]
  erw [Name.fieldLoad .lwu 14 11 24 (KA.findNode + 0x18) start,
      Name.fieldLoad .lwu 20 11 52 (KA.findNode + 0x1c) len,
      Name.fieldLoad .ld 12 11 8 (KA.findNode + 0x1e) total]
  simp only [Load.width, Load.extend, a, d]
  rw [Runtime.Stack.core (KA.findNode + 0x22) 11
        (applyWord (· + ·) (Name.index (Fdt.word dt 36)) (Name.index (Fdt.word dt 8))), applyWord_eq]
  change Early.run _ (frame (loaded r dt) _ m) _ _ = _
  rw [branch .BLTU 12 11 0x9a false (KA.findNode + 0x26) cond]
  rfl

end M0.Runtime.Node.Cpus
