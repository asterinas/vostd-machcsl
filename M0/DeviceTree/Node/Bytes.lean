import M0.DeviceTree.Node.Rules
import M0.Runtime.Stack.File
import M0.DeviceTree.Node.Fields

/-! Connect byte loads through the boot-time linear mapping to the
corresponding bytes of the arbitrary firmware file. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ByteAt (bank : RamBank) (st : Bytes) (m : Memory) (va : PAddr) (v : BitVec 8) : Prop :=
  Stack.ByteAt (w := .initial) bank st m va v

theorem byteLoad {bank : RamBank} {i : Site} {ops : List Site}
    {pc : PAddr} {r : RegMap} {st : Bytes} {m : Memory}
    {va : PAddr} {v : BitVec 8} (signed : Bool) (d rs : Reg) (k : BitVec 12) (npc : PAddr)
    (h : ByteAt bank st m va v) (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load (if signed then .lb else .lbu) d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) bank =
      Early.run npc (frame (r.set d (if signed then BitVec.signExtend 64 v
        else BitVec.setWidth 64 v)) st m) ops bank :=
  Stack.byteLoad (w := .initial) (r := r) (st := st) (m := m) (va := va) (v := v)
    signed d rs k npc h he hp ha hn hd

theorem byteFile {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    (j : Nat) (hj : j < dt.size) :
    ByteAt i.config.ram st (blob pa dt :: m) (Rust.linearVA pa + BitVec.ofNat 64 j) (Dtb.byte dt j) :=
  Stack.byteFile (w := .initial) i above mapped st m j hj

theorem atStructure {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    (j : Nat) (hj : j < Fdt.word dt 36) :
    ByteAt i.config.ram st (blob pa dt :: m) (Find.ptr pa dt + BitVec.ofNat 64 j)
      (Dtb.byte dt (Fdt.word dt 8 + j)) := by
  have bound := i.structureBounds.2.2
  have hb := byteFile i above mapped st m (Fdt.word dt 8+j) (by omega)
  rw [Find.ptr, applyWord_eq, Find.base_eq]
  have eq : BitVec.ofNat 64 (Fdt.word dt 8) = Find.start pa dt := by
    rw [← Find.start_eq pa dt]
    simp
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, eq] at hb
  exact hb

end M0.Runtime.Node
