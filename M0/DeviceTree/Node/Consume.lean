import M0.DeviceTree.Node.Returned

/-! A complete non-recursive property call with arbitrary caller state,
mutable cursor and output slots. The text and byte premises describe
the two read-only DTB slices and the published descriptor. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

variable {base out dst : Nat} {r : RegMap} {v len : PAddr} {x y : Four}
    {st : Bytes} {m : Memory} {dt : File} {pa : PAddr} {key : Fdt.Name}

section
variable [win : Runtime.Stack.Window]

/-- The input bytes used by multiple independent cursor advances. -/
structure Reader (bank : RamBank) (m : Memory) (pa : PAddr) (dt : File) : Prop where
  data : ∀ st, Name.Record bank (⟨Runtime.Stack.base, Runtime.Stack.size, st⟩ :: m) pa dt
  file : ∀ st j, j < dt.size → Runtime.Stack.ByteAt bank st m (Name.location pa j) (Dtb.byte dt j)
  structOk : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size
  endOk : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size
  small : dt.size < 2^64

def keyVA (pa : PAddr) (dt : File) (off : Nat) :=
  Name.location pa (Fdt.word dt 12 + off)

def lookup (dt : File) (off : Nat) :=
  Fdt.cstr dt (Fdt.word dt 12 + off) (Fdt.word dt 32 - off)

theorem prefixRun (c : Runtime.Stack.Context) (layout : Layout base out dst) (args : Call r base out dst)
    (ptr : read st dst 8 = v) (bytes : read st (dst+8) 8 = len)
    (tag : ∀ t, Tag c.bank t m v 3) (size : ∀ t, Located c.bank t m v 4 x)
    (offset : ∀ t, Located c.bank t m v 8 y)
    (pad : 12 + Fdt.align4 x.value.toNat ≤ len.toNat) :
    program.run c.bank KA.nodeProperty (Runtime.Stack.frame r st m) 6 =
      some (KA.strAtOffset, Runtime.Stack.frame (strRegs r v len x y) (changed r st base dst v len x) m) := by
  have := layout.beforeDst
  have p : read (stack r st base) dst 8 = v := by
    simp (disch := omega) only [stack, read_other, ptr]
  have room : 12 + x.value.toNat ≤ len.toNat := by unfold Fdt.align4 at pad; omega
  let s := stack r st base
  have a := save c m layout args.sp args.slice bytes (by omega)
  have b := checkTag c r layout args.slice len p (tag s)
  have d := headerSize c r s m v len (by omega)
  have e := readSize c r (size s) room
  have f := readName c r x (offset s) pad
  have g := prepareName c r s m layout args.slice v len x y pad
  exact Program.chain (Program.chain (Program.chain a b) d) (Program.chain (Program.chain e f) g)

theorem consume (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (layout : Layout base out dst) (args : Call r base out dst)
    (ptr : read st dst 8 = v) (bytes : read st (dst+8) 8 = len)
    (tag : ∀ t, Tag c.bank t m v 3) (size : ∀ t, Located c.bank t m v 4 x)
    (offset : ∀ t, Located c.bank t m v 8 y)
    (pad : 12 + Fdt.align4 x.value.toNat ≤ len.toNat)
    (inside : y.value.toNat < Fdt.word dt 32)
    (valid : lookup dt y.value.toNat = some key)
    (text : Ascii.Text c.bank m (keyVA pa dt y.value.toNat) key.length) :
    ∃ blocks t st', program.run c.bank KA.nodeProperty (Runtime.Stack.frame r st m) blocks =
        some (r.get 1, Runtime.Stack.frame t st' m) ∧ Returned r t ∧
      Values st' out dst v len x (keyVA pa dt y.value.toNat) key.length ∧
      Kept st st' base out dst := by
  let u := strRegs r v len x y
  let s := changed r st base dst v len x
  have first := prefixRun c layout args ptr bytes tag size offset pad
  have pass : Name.Args u base y.value.toNat := by
    refine ⟨pushed args.sp, args.tree, ?_⟩
    change (BitVec.setWidth 64 y.value).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have := layout.low
  have := layout.beforeOut
  have := layout.outFits
  obtain ⟨w, second, called⟩ := Name.atUtf c u s m layout.aligned (by omega) (by omega)
    pass (reader.data _) (reader.file _) reader.endOk reader.small inside valid
  have ra : u.get 1 = (rv_pc% KA.nodeProperty [86]) := rfl
  have even : (u.get 1).toNat % 2 = 0 := by rw [ra]; decide +kernel
  obtain ⟨_,z,q,third,h⟩ := Name.finish c (st := s) layout.aligned layout.low
    (by omega) even called text
  rw [ra] at third
  have buf : z.get 8 = Runtime.Stack.addr out := (h.saved 8 (by decide)).trans args.buf
  have last := pop c layout m h.stack buf args.even (spills layout h)
  exact ⟨_,_,_,Program.chain (Program.chain first second) (Program.chain third last),
    returned args h, outputFields layout h, kept out h⟩
end

end M0.Runtime.Node.Property
