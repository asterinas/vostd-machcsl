import M0.DeviceTree.Node.Consume

/-! Associate the compiled property parser with a location in the
structure block of a DTB. No load results or instruction traces
appear in the logical description of the property. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def address (pa : PAddr) (dt : File) (j : Nat) := Name.location pa (Fdt.word dt 8 + j)
def available (dt : File) (j : Nat) := Name.index (Fdt.word dt 36 - j)
def token (dt : File) (j : Nat) := Fdt.word dt (Fdt.word dt 8 + j)
def count (dt : File) (j : Nat) := token dt (j+4)
def keyOff (dt : File) (j : Nat) := token dt (j+8)
def afterItem (dt : File) (j : Nat) := j + 12 + Fdt.align4 (count dt j)

structure Item (dt : File) (j : Nat) (key : Fdt.Name) : Prop where
  tag : token dt j = 3
  fits : afterItem dt j ≤ Fdt.word dt 36
  inside : keyOff dt j < Fdt.word dt 32
  valid : lookup dt (keyOff dt j) = some key

structure Slice (st : Bytes) (dst : Nat) (pa : PAddr) (dt : File) (j : Nat) : Prop where
  ptr : read st dst 8 = address pa dt j
  len : read st (dst+8) 8 = available dt j

structure Parsed (st : Bytes) (out : Nat) (pa : PAddr) (dt : File) (j : Nat)
    (key : Fdt.Name) : Prop where
  name : read st out 8 = keyVA pa dt (keyOff dt j)
  size : read st (out+8) 8 = Name.index key.length
  raw : read st (out+16) 8 = address pa dt (j+12)
  len : read st (out+24) 8 = Name.index (count dt j)

variable {bank : RamBank} {m : Memory} {dt : File} {pa : PAddr} {j : Nat} {key : Fdt.Name}

section
variable [win : Runtime.Stack.Window]

theorem available_eq (reader : Reader bank m pa dt) (j : Nat) :
    (available dt j).toNat = Fdt.word dt 36 - j := by
  have := reader.structOk
  have := reader.small
  rw [available, Name.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit win in
theorem addr_add (pa : PAddr) (dt : File) (j k : Nat) :
    address pa dt j + BitVec.ofNat 64 k = address pa dt (j+k) := by
  unfold address Name.location
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem Reader.tag (reader : Reader bank m pa dt) {tok : Nat}
    (room : j + 4 ≤ Fdt.word dt 36) (t : token dt j = tok) (small : tok < 256) (st : Bytes) :
    Tag bank st m (address pa dt j) tok := by
  let p := Fdt.word dt 8 + j
  have h : Fdt.be dt p 4 = tok := t
  simp only [Fdt.be] at h
  have byte (k : Nat) (hk : k < 4) :
      Runtime.Stack.ByteAt bank st m (address pa dt j + BitVec.ofNat 64 k) (Dtb.byte dt (p+k)) := by
    rw [addr_add, show p+k = Fdt.word dt 8 + (j+k) by exact Nat.add_assoc _ _ _]
    have := reader.structOk
    exact reader.file st _ (by omega)
  have h0 := byte 0 (by decide)
  have h1 := byte 1 (by decide)
  have h2 := byte 2 (by decide)
  have h3 := byte 3 (by decide)
  unfold Dtb.byte at h0 h1 h2 h3
  rw [show dt.byte (p+0) = 0 by omega] at h0
  rw [show dt.byte (p+1) = 0 by omega] at h1
  rw [show dt.byte (p+2) = 0 by omega] at h2
  rw [show dt.byte (p+3) = tok by omega] at h3
  exact ⟨h0,h1,h2,h3⟩

def four (dt : File) (j : Nat) := Four.bytes dt (Fdt.word dt 8 + j)

omit win in
theorem four_eq (dt : File) (j : Nat) : (four dt j).value.toNat = token dt j := Four.word _ _

theorem Reader.locate (reader : Reader bank m pa dt) (off : Nat)
    (room : j+off+4 ≤ Fdt.word dt 36) (st : Bytes) :
    Located bank st m (address pa dt j) off (four dt (j+off)) := by
  have byte (k : Nat) (hk : k < 4) :
      Runtime.Stack.ByteAt bank st m (address pa dt j + BitVec.ofNat 64 (off+k))
        (Dtb.byte dt (Fdt.word dt 8 + (j+off) + k)) := by
    rw [addr_add, Nat.add_assoc (Fdt.word dt 8), Nat.add_assoc j]
    have := reader.structOk
    exact reader.file st _ (by omega)
  exact ⟨byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)⟩

theorem values (reader : Reader bank m pa dt) (item : Item dt j key)
    {s : Bytes} {out dst : Nat}
    (h : Values s out dst (address pa dt j) (available dt j) (four dt (j+4))
      (keyVA pa dt (keyOff dt j)) key.length) :
    Slice s dst pa dt (afterItem dt j) ∧ Parsed s out pa dt j key := by
  refine ⟨⟨?_,?_⟩,⟨h.key,h.count,?_,?_⟩⟩
  · rw [h.ptr, following, paddedSize, four_eq, show (12 : PAddr) = BitVec.ofNat 64 12 by rfl,
        addr_add, addr_add]
    rfl
  · rw [h.left, remaining]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, paddedSize_eq, four_eq,
      available_eq reader, available_eq reader]
    have := reader.structOk
    have := reader.small
    have h := item.fits
    unfold afterItem count at h ⊢
    change (2^64 - Fdt.align4 (token dt (j+4)) +
      (2^64 - 12 + (Fdt.word dt 36 - j))%(2^64))%(2^64) = _
    omega
  · rw [h.payload]
    exact addr_add pa dt j 12
  rw [h.bytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, four_eq, Name.index, BitVec.toNat_ofNat]
  rfl

theorem run (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt) {base out dst : Nat}
    {r : RegMap} {st : Bytes} (layout : Layout base out dst) (args : Call r base out dst)
    (s : Slice st dst pa dt j) (item : Item dt j key)
    (text : Ascii.Text c.bank m (keyVA pa dt (keyOff dt j)) key.length) :
    ∃ blocks t st', program.run c.bank KA.nodeProperty (Runtime.Stack.frame r st m) blocks =
        some (r.get 1, Runtime.Stack.frame t st' m) ∧ Returned r t ∧
      Slice st' dst pa dt (afterItem dt j) ∧ Parsed st' out pa dt j key ∧ Kept st st' base out dst := by
  have room := item.fits
  unfold afterItem count at room
  have a := reader.tag (by omega) item.tag (by decide)
  have b := reader.locate (j := j) 4 (by omega)
  have d := reader.locate (j := j) 8 (by omega)
  have inside : (four dt (j+8)).value.toNat < Fdt.word dt 32 := by
    rw [four_eq]; exact item.inside
  have valid : lookup dt (four dt (j+8)).value.toNat = some key := by
    rw [four_eq]; exact item.valid
  have ascii : Ascii.Text c.bank m (keyVA pa dt (four dt (j+8)).value.toNat) key.length := by
    rw [four_eq]; exact text
  obtain ⟨blocks,t,st',h,p,v,k⟩ := consume c reader layout args s.ptr s.len a b d
    (by rw [four_eq, available_eq reader]; omega) inside valid ascii
  rw [four_eq] at v
  obtain ⟨l,w⟩ := values reader item v
  exact ⟨blocks,t,st',h,p,l,w,k⟩
end

end M0.Runtime.Node.Property
