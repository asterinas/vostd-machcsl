import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Setup

/-! The scalar prefix stops at the first matching byte or at the first
aligned address, then chooses the vector or residual path. -/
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


private def cutoffCode := rv_sites% KA.snapshot
  [rv_pc% KA.memchrAligned [18],rv_pc% KA.memchrAligned [20]]

omit [Stack.Window] in
theorem cutoff (long : 16 ≤ size) : addr size+(-16) = addr (size-16) := by
  conv => lhs;arg 1;arg 1;rw [←Nat.sub_add_cancel long]
  simp only [addr,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem pass (h : Current s r w j size index)
    (long : 16 ≤ size) (short : index ≤ size) (width : size < 2^64) :
    ∃ t, Family.step mask d (rv_pc% KA.memchrAligned [18]) s =
      some ((if size < index+16 then residual else start),t) ∧
      Bound t r w j size index ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let v := u.set 14 (.lit (addr (size-16)))
    have len : u.get 12 = .lit (addr size) := h.length
    have eq : bcond .BLTU (addr (size-16)) (addr index) = decide (size < index+16) := by
      rw [show bcond .BLTU (addr (size-16)) (addr index) = decide (size-16 < index)
        from Ascii.ult (by omega) (by omega)]
      simp only [decide_eq_decide]
      omega
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,h.used⟩,rfl⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.memchrAligned [18]) ⟨u,xs⟩ cutoffCode = _
    unfold cutoffCode
    rw [writeReg 14 (.simple (.addi 14 12 0xff0)) (.lit (addr (size-16))) (by
        intros;rw [Regs.core,Regs.simple,len,Value.add,
          show addr size+(0xff0 : BitVec 12).signExtend 64 = addr (size-16) from cutoff long]),
      branch (r:=v) .BLTU 14 13 92 (addr (size-16)) (addr index) residual start rfl h.used,eq]
    simp only [decide_eq_true_eq]

theorem lead (h : Current s r w j size index) (text : Text mask d (j+4) size)
    (long : 16 ≤ size) (positive : 0 < index) (short : index ≤ size)
    (aligned : (addr (j+4) + addr index).toNat % 8 = 0)
    (ro : Early.read d.ro (roOffset biasVA) 8 = bias)
    (ready : (Loop.head 64).frame .tree s (j+4) 0 index (s.regs 17) = s) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [13]) s := by
  have inside := text.inside
  have small := text.small
  let res := search d.text (Loop.split 64).test (j+4) index
  have enough : res.bytes index ≤ index := bytes _ _ _
  have run := ByteScan.run (h:=mask) (d:=d) (j:=j+4) (Loop.head 64)
    .tree s (s.regs 17) (Nat.zero_add _) positive (by omega)
    text.small (by change _ ≤ d.size;omega) (by
      intro i lo hi
      change i < j+4+res.bytes index at hi
      apply decide_eq_true
      have ok := text.free (i-(j+4)) (by omega)
      rwa [Nat.add_sub_of_le lo] at ok)
  dsimp only at run
  rw [ready] at run
  change Family.run mask d (rv_pc% KA.memchrAligned [13]) s (res.blocks index) =
    some ((Loop.head 64).finish .tree s (j+4) 0 index index res) at run
  have eq : first d.text (j+4) index = position res := rfl
  cases e : res with
  | hit i x =>
    rw [e] at eq run
    let t := ((Loop.head 64).finish .tree s (j+4) 0 index index (.hit i x)).2
    have live : Live t r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    have hit : t.regs.get 14 = .lit (-addr i) := by
      change Value.lit (-addr (0 + i)) = _
      rw [Nat.zero_add]
    exact (headHit live hit (foundBefore short eq)).path run rfl
  | miss x =>
    rw [e] at eq run
    let t := ((Loop.head 64).finish .tree s (j+4) 0 index index (.miss x)).2
    have live : Current t r w j size index := ⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,rfl,h.name,h.length⟩,h.used⟩
    obtain ⟨u,go,bound,keep⟩ := pass (mask:=mask) (d:=d) live long short (by omega)
    by_cases condition : size < index+16
    · rw [ite_eq_left condition] at go
      exact ((tail bound.toCurrent text eq short).step go keep).path run rfl
    rw [ite_eq_right condition] at go
    exact ((startWide bound text (by omega) aligned eq ro).step go keep).path run rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
