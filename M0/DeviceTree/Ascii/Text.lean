import M0.Layout.FdtKeys
import M0.DeviceTree.Node.Rules

/-! Interface to the ASCII paths of core::str::from_utf8. The bytewise
and aligned 16-byte paths observe the same bounded slice. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def idx (n : Nat) := BitVec.ofNat 64 n
def atByte (p : PAddr) (i : Nat) := p + idx i
def mask : PAddr := 0x8080808080808080
def maskVA := FdtKeys.mask
def maskOffset : Nat := maskVA.toNat - KA.roStart.toNat
def resultPC := rv_pc% KA.fromUtf8 [140]

def LongAt (bank : RamBank) (st : Bytes) (m : Memory) (va v : PAddr) : Prop :=
  let full := (⟨Stack.base, Stack.size, st⟩ : Span) :: m
  legal va 8 bank = true ∧ access (physical va) 8 none full = some (v, full)

structure Text (bank : RamBank) (m : Memory) (p : PAddr) (n : Nat) : Prop where
  small : n < 2^64
  byte : ∀ st i, i < n → ∃ x, ByteAt bank st m (atByte p i) x ∧ x.toNat < 128
  pair : ∀ st i, i + 16 ≤ n → (atByte p i).toNat % 8 = 0 →
    ∃ x y, LongAt bank st m (atByte p i) x ∧ LongAt bank st m (atByte p i + 8) y ∧
      LongAt bank st m maskVA mask ∧ (y ||| x) &&& mask = 0

structure Kept (r t : RegMap) : Prop where
  ra : t.get 1 = r.get 1
  sp : t.get 2 = r.get 2
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  out : t.get 10 = r.get 10
  ptr : t.get 11 = r.get 11
  len : t.get 12 = r.get 12

omit w in
theorem Kept.refl (r : RegMap) : Kept r r := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
omit w in
theorem Kept.trans {r s t : RegMap} (a : Kept r s) (b : Kept s t) : Kept r t :=
  ⟨b.ra.trans a.ra,b.sp.trans a.sp,b.gp.trans a.gp,b.tp.trans a.tp,b.out.trans a.out,
    b.ptr.trans a.ptr,b.len.trans a.len⟩

omit w in
theorem nonnegative {x : BitVec 8} (small : x.toNat < 128) :
    (x.signExtend 64).slt 0 = false := by
  rw [BitVec.slt_eq_decide,BitVec.toInt_signExtend_of_le (by decide)]
  simp [BitVec.toInt]
  split <;> omega

omit w in
theorem idx_eq {i : Nat} (hi : i < 2^64) : (idx i).toNat = i :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hi)

omit w in
theorem idx_succ (i : Nat) : idx i + 1 = idx (i+1) := by simp [idx,BitVec.ofNat_add]
omit w in
theorem ptr_succ (p : PAddr) (i : Nat) : atByte p i + 1 = atByte p (i+1) := by
  rw [atByte,atByte,BitVec.add_assoc,idx_succ]

theorem longLoad {bank : RamBank} {i : Site} {ops : List Site}
    {pc : PAddr} {r : RegMap} {st : Bytes} {m : Memory}
    {va v : PAddr} (d rs : Reg) (k : BitVec 12) (npc : PAddr)
    (h : LongAt bank st m va v) (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load .ld d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) bank =
      Early.run npc (frame (r.set d v) st m) ops bank := by
  rw [Early.run, ite_eq_left hp, ha, hn]
  unfold effective at he
  obtain ⟨hl, hx⟩ := h
  simp only [Act.run, Load.run, frame, withWord_eq, applyWord_eq, he, hd,
    Load.width, hl, Bool.and_self, ite_true, hx, Load.extend, Option.map_some, Option.bind_some]

end M0.Runtime.Ascii
