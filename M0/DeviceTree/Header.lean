import M0.DeviceTree.Parser.Dtb
import M0.Runtime.Count
import M0.Runtime.Reset

/-! Relate the metadata decoded from the firmware input to the words
read and written by the compiled Rust code. -/

namespace M0.Runtime
open MachCSL Iris Iris.BI

theorem headerWord (dt : File) (j : Nat) :
    (Rust.Fdt.word (Dtb.byte dt) j).toNat = Fdt.word dt (4*j) := by
  have hb (k : Nat) : dt.byte k < 2^8 := by
    unfold Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  simp only [Rust.Fdt.word, Dtb.byte, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hb _), Fdt.word, Fdt.be, Nat.add_zero]
  omega

namespace Input
variable {dt : File} {pa : PAddr} {fw : Nat} {m : MachineConfig}
    (i : Input m dt pa fw)

include i in
theorem header : Rust.Fdt.Accepts (Dtb.byte dt) ∧
    (Rust.Fdt.word (Dtb.byte dt) 1).toNat = dt.size := by
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨_, hh, _⟩ := Option.bind_eq_some_iff.mp ht
  unfold Fdt.header at hh
  obtain ⟨_, hn, _⟩ := Option.bind_eq_some_iff.mp hh
  simp only [guard, Pure.pure] at hn
  split at hn <;> try contradiction
  rename_i ha
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  obtain ⟨⟨hle,hm⟩,he⟩ := ha
  have size : (Rust.Fdt.word (Dtb.byte dt) 1).toNat = dt.size := (headerWord dt 1).trans he
  exact ⟨⟨BitVec.eq_of_toNat_eq ((headerWord dt 0).trans hm), size.symm ▸ hle⟩, size⟩

/-- The value stored by SW is the physical ID, even with sparse IDs. -/
theorem storedId (k : Fin i.config.harts) :
    (BitVec.extractLsb' 0 32 (bootHid (i.hart k))).toNat = i.resources.ids.get k := by
  change _ = (i.hart k).val
  have hb := i.hartId_bound k
  simp [bootHid]
  omega

variable [platform : Board] (input : Input machine dt pa fw)

include input in
theorem reachable (mapped : pa.toNat + 40 ≤ 2^39) : Rust.Fdt.Reachable pa :=
  ⟨⟨input.dtb_ram.1, Nat.le_trans (Nat.add_le_add_left input.supported.valid.header _) input.dtb_ram.2⟩,
    mapped⟩

omit platform in
/-- The firmware computes its DTB argument with a signed AUIPC
displacement from a fixed address and a correcting ADDI. -/
theorem stubAddress (a : Reset.Args) : a.blob.toNat < 2^32 := by
  unfold Reset.Args.blob
  suffices ∀ x : BitVec 32,
      (0x80000050#64 + BitVec.signExtend 64 x + BitVec.signExtend 64 0xfb0#12).toNat < 2^32 from
    this _
  intro x
  rw [show BitVec.signExtend 64 0xfb0#12 = 0xffffffffffffffb0#64 by decide]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, decide_eq_true_eq]
  split <;> omega

theorem Stub.mapped {i : Input machine dt pa fw} {k : Fin i.config.harts} {a : Reset.Args}
    (h : i.Stub k a) : pa.toNat + dt.size ≤ 2^39 := by
  have addr := stubAddress a
  have len : dt.size < 2^32 := i.header.2 ▸ (Rust.Fdt.word (Dtb.byte dt) 1).isLt
  rw [← h.address]
  omega

theorem Stub.reachable {i : Input machine dt pa fw} {k : Fin i.config.harts} {a : Reset.Args}
    (h : i.Stub k a) : Rust.Fdt.Reachable pa :=
  i.reachable (Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) h.mapped)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Only the first 40 bytes of the file are owned at this point. -/
theorem headerBytes (img : Image) (firmware : BootImage) :
    Rust.Fdt.headerAt (GF := GF) pa (fun j => (input.initial img firmware).byte (pa.toNat + j)) ⊢
    Rust.Fdt.headerAt pa (Dtb.byte dt) := by
  unfold Rust.Fdt.headerAt
  apply BigSepL.bigSepL_mono
  intro k j hj
  have h : j < 40 := List.mem_range.mp (List.mem_of_getElem? hj)
  dsimp only
  rw [input.blob img firmware j (Nat.lt_of_lt_of_le h input.supported.valid.header)]
  exact .rfl

end Input
end M0.Runtime
