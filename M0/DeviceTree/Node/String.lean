import M0.DeviceTree.Node.Next

/-! The checked program reaches the string table lookup. It carries
the decoded name offset in a1, the device-tree record in a0, and a
four-byte aligned tail slice in the caller's stack frame. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

theorem located {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    (off : Nat) (room : 8 + off + 4 ≤ Fdt.word dt 36) :
    Located i.config.ram st (blob pa dt :: m) (Find.ptr pa dt + 8) off
      (Four.bytes dt (Fdt.word dt 8 + (8+off))) := by
  have byte (k : Nat) (hk : k < 4) :
      ByteAt i.config.ram st (blob pa dt :: m)
        (Find.ptr pa dt + 8 + BitVec.ofNat 64 (off+k))
        (Dtb.byte dt (Fdt.word dt 8 + (8+off) + k)) := by
    rw [show (8 : PAddr) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_assoc (Fdt.word dt 8), Nat.add_assoc 8]
    exact atStructure i above mapped st m _ (by omega)
  exact ⟨byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)⟩

def sizeBytes (dt : File) := Four.bytes dt (Fdt.word dt 8 + 12)
def offsetBytes (dt : File) := Four.bytes dt (Fdt.word dt 8 + 16)
def skipBytes (dt : File) := Fdt.align4 (Fdt.word dt (Fdt.word dt 8 + 12))

structure StringArgs (pa : PAddr) (dt : File) (r : RegMap) (st : Bytes) : Prop where
  sp : r.get 2 = KA.sp - 0x3380
  tree : r.get 10 = KA.deviceTree
  name : (r.get 11).toNat = Name.nameOff dt
  ptr : read st 0xe50 8 = Find.ptr pa dt + 20 + BitVec.ofNat 64 (skipBytes dt)
  len : (read st 0xe58 8).toNat = Fdt.word dt 36 - 20 - skipBytes dt
  link : r.get 1 = (rv_pc% KA.nodeProperty [86])

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem toString (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) (f : RegFile) :
    ∃ r st m, program.run i.config.ram KA.nodeFind (i.tailStart k img f) 72 =
        some (KA.strAtOffset, frame r st (blob pa dt :: m)) ∧
      StringArgs pa dt r st ∧ Published pa dt m := by
  obtain ⟨r, st, m, boot, cur, v, pub⟩ := decode i k ok key mapped hn hp f
  let p := Find.ptr pa dt
  let n := Find.length pa dt
  let z := arguments (active r p n)
  let s := stack z st 0xc80
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have h := (firstChild i hn).prop hp
  have eq : n.toNat = Fdt.word dt 36 := Find.length_eq pa dt
  have len : (n-8).toNat = Fdt.word dt 36 - 8 := by
    rw [BitVec.toNat_sub]
    change (2^64 - 8 + n.toNat)%(2^64) = _
    omega
  have x : (sizeBytes dt).value.toNat = Fdt.word dt (Fdt.word dt 8 + 12) := Four.word _ _
  have room : 12 + (sizeBytes dt).value.toNat ≤ (n-8).toNat := by omega
  have pad : 12 + Fdt.align4 (sizeBytes dt).value.toNat ≤ (n-8).toNat := by rw [x]; omega
  have a := readSize c.window z (v := p+8) (x := sizeBytes dt)
    (located i (bounds i ok).2 mapped s m 4 (by omega)) room
  have b := readName c.window z (v := p+8) (sizeBytes dt) (y := offsetBytes dt)
    (located i (bounds i ok).2 mapped s m 8 (by omega)) pad
  have d := prepareName c.window z s (blob pa dt :: m) findLayout rfl (p+8) (n-8) (sizeBytes dt) (offsetBytes dt) pad
  refine ⟨_, _, m, Program.chain boot (Program.chain (Program.chain a b) d), ?_, pub⟩
  refine ⟨?_, cur.tree, ?_, ?_, ?_, rfl⟩
  · change r.get 2 - 64 = _
    rw [cur.sp]
    decide +kernel
  · change (BitVec.setWidth 64 (offsetBytes dt).value).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact Four.word _ _
  · rw [(updated s (p+8) (n-8) (sizeBytes dt) 0xe50).1, following, paddedSize, x, BitVec.add_assoc p]
    rfl
  · rw [(updated s (p+8) (n-8) (sizeBytes dt) 0xe50).2, remaining, BitVec.toNat_sub,
        paddedSize_eq, x, BitVec.toNat_sub, len]
    unfold skipBytes
    change (2^64 - Fdt.align4 _ + (2^64 - 12 + _)%(2^64))%(2^64) = _
    omega

theorem firstString (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) :
    ∃ r st m, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) 72 =
        some (KA.strAtOffset, frame r st (blob pa dt :: m)) ∧
      StringArgs pa dt r st ∧ Published pa dt m :=
  toString i k (i.tailFits linked.tailLayout fits space) linked.key mapped hn hp (i.handoffFile k)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootString (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (hp : rootTag dt = 3) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.strAtOffset 72) := by
  obtain ⟨_, _, _, h, _⟩ := firstString i k linked fits space mapped hn hp
  exact i.bootSegment k a args linked fits space h

end M0.Runtime.Node.Property
