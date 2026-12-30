import M0.Certificates.Family.Queries.SkipTail.Spec

/-! Turn the mathematical token into the four linked byte loads.
Both byte orders occur in the reader. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.read_iff from M0.Certificates.Family.Queries.NopRun

def BytesAt (mask : Mask) (d : Data) (cs : Cells) (p tag : PAddr) :=
  Nop.byte mask d cs .lbu (p+1) (.lit 0) ∧
  Nop.byte mask d cs .lbu (p+2) (.lit 0) ∧
  Nop.byte mask d cs .lb (p+3) (.lit tag) ∧
  Nop.byte mask d cs .lbu (p+0) (.lit 0)

theorem bytesFor {t : Nat} (src : Source d dt) (cs : Cells) (word : Word dt mask j t) (token : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) :
    BytesAt mask d cs (addr j) (addr t) := by
  have low : t < 128 := by omega
  have inside := word.inside
  have small := src.small
  have forByte (l : ByteScan.Decode) (x : BitVec 8) (k : Nat) (lt : k < 4)
      (eq : dt.byte (j+k) = x.toNat) :=
    (M0.Runtime.Reloc.Family.Queries.Nop.read_iff (mask := mask) (a := addr j + addr k)
      (j := j+k) l x (Model.mk (fun _ => .lit 0) cs) src.text src.size small (by
        simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)])
      (by omega)).mpr ⟨word.free ⟨k,lt⟩,eq⟩
  have value := word.value
  simp only [Fdt.word,Fdt.be,Nat.add_zero] at value
  have tagNat : (BitVec.ofNat 8 t).toNat = t := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have signed : ByteScan.Decode.signed.word (BitVec.ofNat 8 t) = addr t := by
    rcases token with rfl|rfl|rfl|rfl <;> rfl
  have last := forByte .signed (BitVec.ofNat 8 t) 3 (by decide) (by omega)
  rw [signed] at last
  exact ⟨forByte .unsigned 0 1 (by decide) (by change _ = 0; omega),
    forByte .unsigned 0 2 (by decide) (by change _ = 0; omega),last,
    forByte .unsigned 0 0 (by decide) (by change dt.byte j = 0; omega)⟩

theorem bytes {t : Nat} (src : Source d dt) (cs : Cells) (word : Word dt mask j t) (token : t = 1 ∨ t = 2 ∨ t = 4) :
    BytesAt mask d cs (addr j) (addr t) :=
  bytesFor src cs word (by omega)

end M0.Runtime.Reloc.Family.Queries.SkipTail
