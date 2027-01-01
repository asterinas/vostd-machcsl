import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec
import M0.Certificates.Family.Parser
import M0.DeviceTree.Ascii.File

/-! The validator's aligned word loads stay within the name. The
high-bit mask comes from the read-only ELF area, disjoint from every
permitted boot stack window. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [w : Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a : PAddr} {caller v : Value} {j len size i : Nat}

theorem literal {val : PAddr}
    (eq : Early.read d.ro (roOffset p) 8 = val)
    (loc : KA.stackTop.toNat ≤ (physical p).toNat ∧
      (physical p).toNat+8 ≤ initRoPA.toNat + initRoSize := by decide +kernel)
    (al : (Early.mapped p && p.toNat % 8 == 0 && (physical p).toNat % 8 == 0) = true :=
      by decide +kernel)
    (ro : inRO p 8 = true := by decide +kernel) :
    fetch d cs .ld (.lit p) = some (.lit val) := by
  have top : Stack.base.toNat + Stack.size ≤ KA.stackTop.toNat := by
    have low := w.low
    have count := w.bound
    have large : 0x10000 ≤ KA.stackTop.toNat := by decide +kernel
    have depth : (BitVec.ofNat 64 w.depth).toNat = w.depth :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
    change (KA.stackTop - BitVec.ofNat 64 w.depth).toNat + w.size ≤ _
    have le : (BitVec.ofNat 64 w.depth).toNat ≤ KA.stackTop.toNat := by rw [depth];exact Nat.le_trans low large
    rw [BitVec.toNat_sub_of_le le,depth]
    omega
  have legal : legal p 8 Stack.localBank = true := by
    obtain ⟨_,_,_,_,base,_,limit⟩ := Stack.bounds
    have range : Stack.localBank.contains (physical p) 8 := by
      rw [RamBank.contains,base,limit]
      omega
    rw [Early.legal,decide_eq_true range]
    rw [al]
  have outside : ¬ inStack p 8 = true := by
    simp only [inStack,Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [fetch,ite_eq_left (show Early.legal p Load.ld.width Stack.localBank = true from legal),
    ite_eq_right (show ¬inStack p Load.ld.width = true from outside),
    ite_eq_left (show inRO p Load.ld.width = true from ro)]
  change some (Value.lit (Early.read d.ro (roOffset p) 8)) = _
  rw [eq]

theorem maskRead (t : Text mask d j size) (wide : 16 ≤ size) :
    fetch d cs .ld (.lit FdtKeys.mask) = some (.lit Ascii.mask) := by
  exact literal (p:=FdtKeys.mask) (t.words wide)

theorem word (t : Text mask d j size) (hi : i+8 ≤ size)
    (aligned : (addr j + addr i).toNat % 8 = 0) :
    Nop.byte mask d cs .ld (addr j + addr i) (.lit (Early.read d.text (j + i) 8)) := by
  have inside := t.inside
  have small := t.small
  have eq : (addr j + addr i).toNat = j + i := by
    rw [show addr j + addr i = addr (j + i) by simp [addr,BitVec.ofNat_add]]
    exact Ascii.idx_eq (by omega)
  constructor
  · rw [eq]
    exact Mask.part t.span (by omega) (by change j + i + 8 ≤ j+size;omega)
  have ok : readable d (addr j + addr i) 8 = true := by
    simp only [readable,Bool.and_eq_true]
    exact ⟨⟨by decide,beq_iff_eq.mpr aligned⟩,decide_eq_true (by rw [eq];omega)⟩
  rw [fetch,ite_eq_left (show readable d (addr j + addr i) Load.ld.width = true from ok),eq]
  rfl

theorem pair (text : Text mask d j size) (hi : i+16 ≤ size)
    (aligned : (addr j + addr i).toNat % 8 = 0) :
    Nop.byte mask d cs .ld (addr j + addr i+0) (.lit (Early.read d.text (j + i) 8)) ∧
    Nop.byte mask d cs .ld (addr j + addr i+8) (.lit (Early.read d.text (j + i+8) 8)) := by
  let p := addr j + addr i
  let x := Early.read d.text (j + i) 8
  let y := Early.read d.text (j + i + 8) 8
  have one : Nop.byte mask d cs .ld (p+0) (.lit x) := by
    rw [show p+(0:PAddr) = p from BitVec.add_zero p]
    exact word text (by omega) aligned
  have two : Nop.byte mask d cs .ld (p+8) (.lit y) := by
    have ea : p+8 = addr j + addr (i+8) := by
      unfold p
      rw [BitVec.add_assoc]; simp only [addr,BitVec.ofNat_add];rfl
    have al : (addr j + addr (i+8)).toNat % 8 = 0 := by
      rw [← ea,BitVec.toNat_add]
      change (p.toNat + 8) % 2^64 % 8 = 0
      change p.toNat % 8 = 0 at aligned
      omega
    rw [ea]
    unfold y
    rw [Nat.add_assoc]
    exact word text (by omega) al
  exact ⟨one,two⟩

omit w in
theorem clean (t : Text mask d j size) (hi : i+16 ≤ size) :
    (Early.read d.text (j + i+8) 8 ||| Early.read d.text (j + i) 8) &&& Ascii.mask = 0 := by
  have one := Ascii.clearWord d.text (j + i) (fun k hk => by
    rw [Nat.add_assoc];exact t.ascii _ (by omega))
  have two := Ascii.clearWord d.text (j + i+8) (fun k hk => by
    rw [Nat.add_assoc,Nat.add_assoc]; exact t.ascii _ (by omega))
  rw [BitVec.and_or_distrib_right,one,two]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
