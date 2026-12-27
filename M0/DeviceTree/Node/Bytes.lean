import M0.DeviceTree.Node.Rules
import M0.DeviceTree.Node.Fields

/-! Connect byte loads through the boot-time linear mapping to the
corresponding bytes of the arbitrary firmware file. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ByteAt (bank : RamBank) (st : Bytes) (m : Memory) (va : PAddr) (v : BitVec 8) : Prop :=
  let full := (⟨initStackPA, initStackSize, st⟩ : Span) :: m
  legal va 1 bank = true ∧ access (physical va) 1 none full = some (v, full)

theorem byteLoad {bank : RamBank} {i : Site} {ops : List Site}
    {pc : PAddr} {r : RegMap} {st : Bytes} {m : Memory}
    {va : PAddr} {v : BitVec 8} (signed : Bool) (d rs : Reg) (k : BitVec 12) (npc : PAddr)
    (h : ByteAt bank st m va v) (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load (if signed then .lb else .lbu) d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) bank =
      Early.run npc (frame (r.set d (if signed then BitVec.signExtend 64 v
        else BitVec.setWidth 64 v)) st m) ops bank := by
  rw [Early.run, ite_eq_left hp, ha, hn]
  unfold effective at he
  obtain ⟨hl, hx⟩ := h
  cases signed <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [Act.run, Load.run, frame, withWord_eq, applyWord_eq, he, hl, hd, Bool.and_self,
      ite_true, Load.width, hx, Load.extend,
      Option.map_some, Option.bind_some]

theorem byteFile {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    (j : Nat) (hj : j < dt.size) :
    ByteAt i.config.ram st (blob pa dt :: m) (Rust.linearVA pa + BitVec.ofNat 64 j) (Dtb.byte dt j) := by
  let va := Rust.linearVA pa + BitVec.ofNat 64 j
  have hv : va.toNat = 0xffff800000000000 + pa.toNat + j := by
    simp [va, Rust.linearVA]
    omega
  have hp : (physical va).toNat = pa.toNat + j := by
    rw [physical, ite_eq_right (by omega), physLinear]
    simp [hv]
    omega
  have hr : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at hr
  have valid : i.config.ram.contains (physical va) 1 := by
    unfold RamBank.contains at *
    omega
  have good : legal va 1 i.config.ram = true := by
    simp only [legal, Early.mapped, ite_eq_right (show ¬ 0xffffffff80200000 ≤ va.toNat by omega),
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_one]
    exact ⟨⟨⟨⟨by omega, by omega⟩, True.intro⟩, True.intro⟩, valid⟩
  have low : initStackPA.toNat + initStackSize ≤ localBank.limit := by decide +kernel
  have off : ¬ (Span.mk initStackPA initStackSize st).covers (physical va) 1 = true := by
    simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have on : (blob pa dt).covers (physical va) 1 = true := by
    change (decide (pa.toNat ≤ (physical va).toNat) &&
      decide ((physical va).toNat + 1 ≤ pa.toNat + dt.size)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have index : (blob pa dt).offset (physical va) = j := by
    simp [Span.offset, blob, hp]
  refine ⟨good, ?_⟩
  change access (physical va) 1 none _ = _
  rw [access, ite_eq_right off, access, ite_eq_left on, Option.map_some, Span.read, index]
  simp [blob, Span.set, Early.read]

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
