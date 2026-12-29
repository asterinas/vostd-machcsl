import M0.DeviceTree.Node.Head
import M0.DeviceTree.Node.Bytes

/-! The machine assembles the token in little-endian order and compares
it against the byte-reversed constants for FDT_NOP and FDT_BEGIN_NODE. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

structure Begin (bank : RamBank) (st : Bytes) (m : Memory) (p : PAddr) : Prop where
  hi : ByteAt bank st m (p + 0) 0
  b1 : ByteAt bank st m (p + 1) 0
  b2 : ByteAt bank st m (p + 2) 0
  lo : ByteAt bank st m (p + 3) 1

def tokenRegs (r : RegMap) (p n : PAddr) : RegMap :=
  let r := ((checked r n).set 16 0).set 13 p
  let r := ((r.set 27 (n + (-4))).set 14 0x4000000).set 15 7
  let r := (r.set 25 0).set 21 p
  let r := (((r.set 16 0).set 17 0).set 5 1).set 6 0
  let r := ((r.set 16 0).set 17 0).set 5 0x1000000
  ((r.set 16 0).set 17 0x1000000).set 16 0x1000000

theorem beginToken (c : Context) {r : RegMap} {st : Bytes} {m : Memory}
    (slice : r.get 9 = KA.sp - 0x31b0) (n p : PAddr) (ptr : read st 0xe50 8 = p) (bytes : Begin c.bank st m p) :
    program.run c.bank (rv_pc% KA.nodeFind [41]) (frame (checked r n) st m) 1 =
      some ((rv_pc% KA.nodeFind [65]), frame (tokenRegs r p n) st m) := by
  have addr : effective ((checked r n).set 16 0) 9 0 = KA.sp - 0x31b0 := by
    change r.get 9 + BitVec.signExtend 64 (0#12) = _
    rw [slice]
    kernel_rfl
  rw [one Blocks.nodeFind_at41]
  simp only [sites, Blocks.nodeFind_at41, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [42]) 16 0,
    stackLoad c .ld 13 9 0 (KA.sp - 0x31b0) (rv_pc% KA.nodeFind [43]) 0xe50 addr]
  simp only [Load.extend, Load.width, ptr]
  rw [core (rv_pc% KA.nodeFind [44]) 27 (applyWord (· + ·) n (-4)),
    core (rv_pc% KA.nodeFind [45]) 14 0x4000000, core (rv_pc% KA.nodeFind [46]) 15 7,
    core (rv_pc% KA.nodeFind [47]) 25 0, core (rv_pc% KA.nodeFind [48]) 21 (applyWord (· + ·) p 0)]
  rw [show applyWord (· + ·) p 0 = p by simp [applyWord_eq], applyWord_eq]
  rw [byteLoad false 16 21 1 (rv_pc% KA.nodeFind [49]) bytes.b1,
    byteLoad false 17 21 2 (rv_pc% KA.nodeFind [50]) bytes.b2,
    byteLoad true 5 21 3 (rv_pc% KA.nodeFind [51]) bytes.lo,
    byteLoad false 6 21 0 (rv_pc% KA.nodeFind [52]) bytes.hi]
  rfl

theorem dispatch (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (n p : PAddr) :
    program.run c.bank (rv_pc% KA.nodeFind [65]) (frame (tokenRegs r p n) st m) 1 =
      some ((rv_pc% KA.nodeFind [67]), frame ((tokenRegs r p n).set 12 0x1000000) st m) := by
  kernel_rfl

/-- Discovery ensures the word is either FDT_BEGIN_NODE or FDT_NOP.
The linked table currently covers the entry without a leading NOP. -/
def NoLeadingNop (dt : File) : Prop := Fdt.word dt (Fdt.word dt 8) ≠ 4

theorem beginBytes {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (st : Bytes) (m : Memory) :
    Begin i.config.ram st (blob pa dt :: m) (Find.ptr pa dt) := by
  let off := Fdt.word dt 8
  have h : Fdt.be dt off 4 = 1 := (firstToken i).2.resolve_right hn
  simp only [Fdt.be] at h
  have len := (firstToken i).1
  have byte (j : Nat) (hj : j < 4) := atStructure i above mapped st m j (by omega)
  have h0 := byte 0 (by decide)
  have h1 := byte 1 (by decide)
  have h2 := byte 2 (by decide)
  have h3 := byte 3 (by decide)
  unfold off at h
  unfold Dtb.byte at h0 h1 h2 h3
  rw [show dt.byte (Fdt.word dt 8 + 0) = 0 by omega] at h0
  rw [show dt.byte (Fdt.word dt 8 + 1) = 0 by omega] at h1
  rw [show dt.byte (Fdt.word dt 8 + 2) = 0 by omega] at h2
  rw [show dt.byte (Fdt.word dt 8 + 3) = 1 by omega] at h3
  exact ⟨h0, h1, h2, h3⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem firstDispatch (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (f : RegFile) :
    ∃ r st m,
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 22 =
        some ((rv_pc% KA.nodeFind [67]), frame ((tokenRegs r (Find.ptr pa dt) (Find.length pa dt)).set
          12 0x1000000) st (blob pa dt :: m)) ∧ Split r ∧ Slash st ∧ r.get 8 = rootOut ∧ PublishedFrom pa dt m img := by
  obtain ⟨r, st, m, hr, split, slash, ptr, len, out, pub⟩ := splitInput i k ok key f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have full : 4 ≤ (Find.length pa dt).toNat := by
    rw [Find.length_eq]
    exact Nat.le_trans (by decide : 4 ≤ 8) (firstToken i).1
  have check := lengthCheck c (blob pa dt :: m) split.slice _ len full
  have token := beginToken c split.slice (Find.length pa dt) _ ptr
    (beginBytes i (bounds i ok).2 mapped hn st m)
  have jump := dispatch c r st (blob pa dt :: m) (Find.length pa dt) (Find.ptr pa dt)
  exact ⟨r, st, m, Program.chain (Program.chain (Program.chain hr check) token) jump, split, slash, out, pub⟩

end M0.Runtime.Node
