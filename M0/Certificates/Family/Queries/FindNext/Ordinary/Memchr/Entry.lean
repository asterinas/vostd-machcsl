import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Head

/-! Memchr's call site in the string split helper and the
alignment dispatch. Both aligned and non-aligned names share the same return PC. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


def alignedPC := rv_pc% KA.memchrAligned [3]
private def alignCode := rv_sites% KA.snapshot [KA.memchrAligned,alignedPC]

theorem align (h : Begin s r w j size) :
    ∃ t, Family.step mask d KA.memchrAligned s =
      some ((if leadBytes (addr (j+4)) = 0 then alignedPC else misaligned),t) ∧
      Begin t r w j size ∧ t.cells = s.cells ∧
      t.regs.get 13 = .ptr ((addr (j+4)+7) &&& (-8)) := by
  cases s with
  | mk u xs =>
    let p := addr (j+4)
    let q := (p+7) &&& (-8)
    let v := (u.set 13 (.ptr (p+7))).set 13 (.ptr q)
    have ptr : u.get 11 = .ptr p := h.name
    have same : v.get 11 = .ptr p := h.name
    have used : v.get 13 = .ptr q := rfl
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,rfl,rfl⟩
    change Family.sites mask d KA.memchrAligned ⟨u,xs⟩ alignCode = _
    unfold alignCode
    rw [writeReg 13 (.simple (.addi 13 11 7)) (.ptr (p+7)) (by
        intros;rw [Regs.core,Regs.simple,ptr];rfl),
      writeReg 13 (.andi 13 13 0xff8) (.ptr q) (by intros;rw [Regs.core];rfl)]
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.memchrAligned [2]) alignedPC ⟨v,xs⟩
      (.core (.simple (.branch .BNE 13 11 12)))).bind _ = _
    have ok : (13 : BitVec 5) ≠ 0 ∧
        ((rv_pc% KA.memchrAligned [2]) + (12 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide +kernel
    simp only [act,Regs.core,Regs.simple,ite_eq_left ok,used,same,Value.test]
    by_cases eq : leadBytes p = 0
    · rw [ite_eq_left eq,show bcond .BNE q p = false from
        bne_eq_false_iff_eq.mpr ((already p).mpr eq)]
      rfl
    rw [ite_eq_right eq,show bcond .BNE q p = true from
      bne_iff_ne.mpr (fun same => eq ((already p).mp same))]
    rfl

private def callCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [46],ret]

theorem call (h : Seeking s r w j size) (long : 16 ≤ size) :
    ∃ t, Family.step mask d (dispatch size) s = some (KA.memchrAligned,t) ∧
      Begin t r w j size ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let v := ((u.set 10 (.lit 64)).set 1 (.lit ((rv_pc% KA.splitNext [47])+0x4000))).set 1 (.lit ret)
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,rfl⟩,rfl,h.name,h.length⟩,rfl⟩
    rw [dispatch,ite_eq_left (by omega)]
    change Family.sites mask d (rv_pc% KA.splitNext [46]) ⟨u,xs⟩ callCode = _
    unfold callCode
    rw [SkipEnter.move 10 19 (.lit 64) h.delimiter]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
