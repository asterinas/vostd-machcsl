import M0.Runtime.Stack.Rules
import M0.DeviceTree.Node.Bytes

/-! Abstract the four fields read by str_at_offset. Callers may use
any memory layout satisfying the four physical reads. The initial
find_node path obtains them from the published global record. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.PostFdt
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def Located (bank : RamBank) (m : Memory) (va : PAddr) (n : Nat) (w : BitVec (8*n)) : Prop :=
  legal va n bank = true ∧ access (physical va) n none m = some (w,m)

structure Record (bank : RamBank) (m : Memory) (pa : PAddr) (dt : File) : Prop where
  base : Located bank m (KA.deviceTree + 0) 8 (Rust.linearVA pa)
  size : Located bank m (KA.deviceTree + 8) 8 (BitVec.ofNat 64 dt.size)
  start : Located bank m (KA.deviceTree + 28) 4 (BitVec.ofNat 32 (Fdt.word dt 12))
  bytes : Located bank m (KA.deviceTree + 48) 4 (BitVec.ofNat 32 (Fdt.word dt 32))

section
variable [win : Runtime.Stack.Window]

theorem fieldLoad {bank : RamBank} {i : Site} {ops : List Site}
    {pc : PAddr} {r : RegMap} {st : Bytes} {m : Memory}
    (op : Load) (d rs : Reg) (k : BitVec 12) (npc : PAddr)
    {va : PAddr} {v : BitVec (8*op.width)}
    (h : Located bank (⟨Runtime.Stack.base, Runtime.Stack.size, st⟩ :: m) va op.width v)
    (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide +kernel) :
    Early.run pc (Runtime.Stack.frame r st m) (i :: ops) bank =
      Early.run npc (Runtime.Stack.frame (r.set d (op.extend v)) st m) ops bank := by
  rw [Early.run, ite_eq_left hp, ha, hn]
  unfold effective at he
  obtain ⟨hl, hx⟩ := h
  simp only [Act.run, Load.run, Runtime.Stack.frame, withWord_eq, applyWord_eq, he, hl, hd, Bool.and_self,
    ite_true, hx, Option.map_some, Option.bind_some]
end

private def area : RamBank := ⟨globalPA.toNat, 56⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image}

private theorem accessRaw (ok : i.tailOK img = true) {m : Memory}
    (pub : Published pa dt m) (st : Bytes) (off n : Nat)
    (positive : 0 < n := by decide +kernel)
    (hl : legal (KA.deviceTree + BitVec.ofNat 64 off) n area = true := by decide +kernel)
    (hc : (Span.mk globalPA 56 (fun _ => 0)).covers
      (physical (KA.deviceTree + BitVec.ofNat 64 off)) n = true := by decide +kernel)
    (ho : (Span.mk globalPA 56 (fun _ => 0)).offset
      (physical (KA.deviceTree + BitVec.ofNat 64 off)) = off := by decide +kernel)
    (hsp : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (KA.deviceTree + BitVec.ofNat 64 off)) n = false := by decide +kernel)
    (hro : (Span.mk initRoPA initRoSize (fun _ => 0)).covers
      (physical (KA.deviceTree + BitVec.ofNat 64 off)) n = false := by decide +kernel) :
    Located i.config.ram (⟨initStackPA, initStackSize, st⟩ :: blob pa dt :: m)
      (KA.deviceTree + BitVec.ofNat 64 off) n (read (Find.raw pa dt) off n) := by
  let va := KA.deviceTree + BitVec.ofNat 64 off
  have bottom : i.config.ram.base ≤ area.base := Nat.le_trans (bounds i ok).1.1 (by decide +kernel)
  have top : area.limit ≤ pa.toNat := by
    simp only [Input.tailOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Nat.le_trans (by decide +kernel : area.limit ≤ Input.Tail.apPA.toNat)
      (Nat.le_trans (Nat.le_add_right _ _) ok.2)
  have allowed : area.Within i.config.ram := ⟨bottom, Nat.le_trans top (Nat.le_of_lt i.placement)⟩
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hl
  have skip : (blob pa dt).covers (physical va) n = false := by
    have small := hl.2.2
    change (physical va).toNat + n ≤ area.limit at small
    change (decide (pa.toNat ≤ (physical va).toNat) &&
      decide ((physical va).toNat + n ≤ pa.toNat + dt.size)) = false
    rw [decide_eq_false (by omega : ¬ pa.toNat ≤ (physical va).toNat), Bool.false_and]
  refine ⟨?_, ?_⟩
  · simp only [legal, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl.1, allowed.contains hl.2⟩
  obtain ⟨ro,rest,rfl⟩ := pub
  change (Span.mk initStackPA initStackSize st).covers (physical va) n = false at hsp
  change (Span.mk initRoPA initRoSize ro).covers (physical va) n = false at hro
  change (Span.mk globalPA 56 (Find.raw pa dt)).covers (physical va) n = true at hc
  change (Span.mk globalPA 56 (Find.raw pa dt)).offset (physical va) = off at ho
  change access (physical va) n none _ = _
  rw [access, hsp, ite_eq_right (by decide), access, skip, ite_eq_right (by decide),
    access, hro, ite_eq_right (by decide), access, ite_eq_left hc, Span.read, ho]
  rfl

private theorem stringStart (pa : PAddr) (dt : File) :
    read (Find.raw pa dt) 28 4 = Rust.Fdt.word (Dtb.byte dt) 3 := by
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj, Find.raw, show (28 + j)/8 = 3 by omega, show (28 + j)%8 = 4+j by omega]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 3 ++ Rust.Fdt.word (Dtb.byte dt) 2) (4+j) = _
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [nthByte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_append, ite_eq_right (show ¬ 8 * (4+j) + b < 32 by omega),
    show 8 * (4+j) + b - 32 = 8 * j + b by omega]

private theorem stringSize (pa : PAddr) (dt : File) :
    read (Find.raw pa dt) 48 4 = Rust.Fdt.word (Dtb.byte dt) 8 := by
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj, Find.raw, show (48 + j)/8 = 6 by omega, show (48 + j)%8 = j by omega]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 9 ++ Rust.Fdt.word (Dtb.byte dt) 8) j = _
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [nthByte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_append, ite_eq_left (show 8 * j + b < 32 by omega)]

theorem record (ok : i.tailOK img = true) {m : Memory}
    (pub : Published pa dt m) (st : Bytes) :
    Record i.config.ram (⟨initStackPA, initStackSize, st⟩ :: blob pa dt :: m) pa dt := by
  have sz : read (Find.raw pa dt) 8 8 = BitVec.ofNat 64 dt.size := by
    have h := Find.load64 pa dt 1
    change read (Find.raw pa dt) 8 8 = BitVec.setWidth 64 (Rust.Fdt.word (Dtb.byte dt) 1) at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, i.header.2]
  have a : read (Find.raw pa dt) 28 4 = BitVec.ofNat 32 (Fdt.word dt 12) := by
    rw [stringStart, ← show (Rust.Fdt.word (Dtb.byte dt) 3).toNat = Fdt.word dt 12 from headerWord _ 3]
    simp
  have b : read (Find.raw pa dt) 48 4 = BitVec.ofNat 32 (Fdt.word dt 32) := by
    rw [stringSize, ← show (Rust.Fdt.word (Dtb.byte dt) 8).toNat = Fdt.word dt 32 from headerWord _ 8]
    simp
  constructor
  · exact (show read (Find.raw pa dt) 0 8 = Rust.linearVA pa from Find.base_eq pa dt) ▸
      accessRaw i ok pub st 0 8
  · rw [← sz]
    exact accessRaw i ok pub st 8 8
  · rw [← a]
    exact accessRaw i ok pub st 28 4
  · rw [← b]
    exact accessRaw i ok pub st 48 4

end M0.Runtime.Node.Name
