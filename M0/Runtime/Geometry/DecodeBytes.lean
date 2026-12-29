import M0.Runtime.Geometry.Decode

/-! Read the eight bytes of an FDT tuple from the machine's actual
memory. The start index can be unaligned, and the load order is the
order used by the linked RISC-V implementation. -/

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open M0.Runtime.Geometry.BigEndian

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

structure ByteAt (bank : RamBank) (m : Memory) (va : PAddr) (v : BitVec 8) : Prop where
  legal : Early.legal va 1 bank = true
  byte : Report.Word m (physical va) 1 v

structure Octets (bank : RamBank) (m : Memory) (ptr : PAddr) (x : Eight) : Prop where
  a : ByteAt bank m (ptr + 0) x.a
  b : ByteAt bank m (ptr + 1) x.b
  c : ByteAt bank m (ptr + 2) x.c
  d : ByteAt bank m (ptr + 3) x.d
  e : ByteAt bank m (ptr + 4) x.e
  f : ByteAt bank m (ptr + 5) x.f
  g : ByteAt bank m (ptr + 6) x.g
  h : ByteAt bank m (ptr + 7) x.h

def blob (pa : PAddr) (dt : File) : Span := ⟨pa,dt.size,Dtb.byte dt⟩

theorem byteFile {bank : RamBank} {m : Memory} {pa : PAddr} {dt : File}
    (hr : bank.contains pa dt.size) (mapped : pa.toNat + dt.size ≤ 2^39)
    (sep : View.separated m) (has : View.hasSpan m (blob pa dt))
    (j : Nat) (hj : j < dt.size) :
    ByteAt bank m (Rust.linearVA pa + BitVec.ofNat 64 j) (Dtb.byte dt j) := by
  let va := Rust.linearVA pa + BitVec.ofNat 64 j
  have hv : va.toNat = 0xffff800000000000 + pa.toNat + j := by
    simp [va, Rust.linearVA]
    omega
  have hp : (physical va).toNat = pa.toNat + j := by
    rw [physical, ite_eq_right (by omega), physLinear]
    simp [hv]
    omega
  have valid : bank.contains (physical va) 1 := by
    unfold RamBank.contains at *
    omega
  have good : legal va 1 bank = true := by
    simp only [legal, Early.mapped, ite_eq_right (show ¬ 0xffffffff80200000 ≤ va.toNat by omega),
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_one]
    exact ⟨⟨⟨⟨by omega, by omega⟩, True.intro⟩, True.intro⟩, valid⟩
  have hit : (blob pa dt).covers (physical va) 1 = true := by
    simp only [Span.covers,blob,Bool.and_eq_true,decide_eq_true_eq,hp]
    omega
  refine ⟨good,(View.field sep has hit).mpr ?_⟩
  simp [Span.read,Span.offset,blob,hp,Early.read]

theorem octetsFile {bank : RamBank} {m : Memory} {pa : PAddr} {dt : File}
    (hr : bank.contains pa dt.size) (mapped : pa.toNat + dt.size ≤ 2^39)
    (sep : View.separated m) (has : View.hasSpan m (blob pa dt))
    (j : Nat) (hj : j+8 ≤ dt.size) :
    Octets bank m (Rust.linearVA pa + BitVec.ofNat 64 j) (Eight.fromFile dt j) := by
  have h (n : Nat) (hn : n < 8) := byteFile hr mapped sep has (j+n) (by omega)
  simp only [BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact ⟨h 0 (by decide),
    h 1 (by decide),
    h 2 (by decide),
    h 3 (by decide),
    h 4 (by decide),
    h 5 (by decide),
    h 6 (by decide),
    h 7 (by decide)⟩

def reads : List Site := rv_sites% KA.snapshot [(rv_pc% KA.fdtU64 [4]),(rv_pc% KA.fdtU64 [12])]

private theorem loadByte {bank : RamBank} {m : Memory} {i : Site} {xs : List Site}
    {p : PAddr} {r : RegMap} {va : PAddr} {v : BitVec 8}
    (d : Reg) (k : BitVec 12) (npc : PAddr)
    (h : ByteAt bank m va v) (he : effective r 13 k = va := by kernel_rfl)
    (hp : p = i.pc := by kernel_rfl)
    (ha : i.act = .load .lbu d 13 k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : d ≠ 0 := by decide +kernel) :
    Early.run p ⟨r,m⟩ (i :: xs) bank =
      Early.run npc ⟨r.set d (u v),m⟩ xs bank := by
  rw [Early.run, ite_eq_left hp, ha, hn,
    Allocation.load (op := .lbu) he rfl h.legal h.byte hd]
  rfl

theorem readBytes {bank : RamBank} {m : Memory} {ptr : PAddr} {x : Eight}
    (r : RegMap) (h : Octets bank m ptr x) :
    Early.run (pc 0xa) ⟨r.set 13 ptr,m⟩ reads bank =
      some (pc 0x2a,⟨loaded (r.set 13 ptr) x,m⟩) := by
  unfold reads
  rw [loadByte 11 5 (pc 0xe) h.f]
  rw [loadByte 14 1 (pc 0x12) h.b]
  rw [loadByte 15 0 (pc 0x16) h.a]
  rw [loadByte 16 2 (pc 0x1a) h.c]
  rw [loadByte 17 3 (pc 0x1e) h.d]
  rw [loadByte 5 4 (pc 0x22) h.e]
  rw [loadByte 6 6 (pc 0x26) h.g]
  rw [loadByte 7 7 (pc 0x2a) h.h]
  rfl

end M0.Runtime.Geometry.Decode
