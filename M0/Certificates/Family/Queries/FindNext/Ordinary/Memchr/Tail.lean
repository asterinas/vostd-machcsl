import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Exit
import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Search

/-! At the first possibly matching vector, or on the final partial
vector, the byte loop resumes at the unconsumed offset. -/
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


private def testCode := rv_sites% KA.snapshot
  [rv_pc% KA.memchrAligned [43],rv_pc% KA.memchrAligned [44]]

private theorem test (h : Current s r w j size index)
    (width : size < 2^64) (short : index ≤ size) :
    Family.step mask d (rv_pc% KA.memchrAligned [43]) s =
      some ((if size = index then rv_pc% KA.memchrAligned [52] else rv_pc% KA.memchrAligned [44]),s) := by
  cases s with
  | mk u xs =>
    have eq : addr size = addr index ↔ size = index := by
      refine ⟨fun same => ?_,fun same => by rw [same]⟩
      have e := congrArg BitVec.toNat same
      rwa [natEq width,natEq (show index < 2^64 by omega)] at e
    change Family.sites mask d (rv_pc% KA.memchrAligned [43]) ⟨u,xs⟩ testCode = _
    unfold testCode
    rw [branch .BEQ 12 13 32 (addr size) (addr index) (rv_pc% KA.memchrAligned [52])
      (rv_pc% KA.memchrAligned [44]) h.length h.used]
    change some (if addr size == addr index then _ else _,_) = _
    simp only [beq_iff_eq,eq]

private def setCode := rv_sites% KA.snapshot
  [rv_pc% KA.memchrAligned [44],rv_pc% KA.memchrAligned [47]]

private theorem setup (h : Current s r w j size index) :
    ∃ t, Family.step mask d (rv_pc% KA.memchrAligned [44]) s =
      some (rv_pc% KA.memchrAligned [47],t) ∧ Live t r w j size ∧ t.cells = s.cells ∧
      (Loop.finishAligned 64).frame .tree t (j+4 + index) index size (t.regs 13) = t := by
  cases s with
  | mk u xs =>
    let a := u.set 14 (.ptr (addr (j+4 + index)))
    let b := a.set 11 (.lit (-addr index))
    let v := b.set 12 (.lit (-addr size))
    have name : u.get 11 = .ptr (addr (j+4)) := h.name
    have used : u.get 13 = .lit (addr index) := h.used
    have used' : a.get 13 = .lit (addr index) := h.used
    have len : b.get 12 = .lit (addr size) := h.length
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,rfl,?_⟩
    · change Family.sites mask d (rv_pc% KA.memchrAligned [44]) ⟨u,xs⟩ setCode = _
      unfold setCode
      rw [writeReg 14 (.simple (.add 14 11 13)) (.ptr (addr (j+4 + index))) (r:=u) (by
          intros;rw [Regs.core,Regs.simple,name,used,Value.add,
            show addr (j+4)+addr index = addr (j+4 + index) by simp [addr,BitVec.ofNat_add]]),
        writeReg 11 (.simple (.sub 11 0 13)) (.lit (-addr index)) (r:=a) (by
          intros;rw [Regs.core,Regs.simple,used',show a.get 0 = .lit 0 from rfl,Value.sub,
            show (0:PAddr)-addr index = -addr index from BitVec.zero_sub _]),
        writeReg 12 (.simple (.sub 12 0 12)) (.lit (-addr size)) (r:=b) (by
          intros;rw [Regs.core,Regs.simple,len,show b.get 0 = .lit 0 from rfl,Value.sub,
            show (0:PAddr)-addr size = -addr size from BitVec.zero_sub _])]
      rfl
    change Model.mk (((((v.set 12 (.lit (-addr size))).set 10 (.lit 64)).set 11
      (.lit (-addr index))).set 14 (.ptr (addr (j+4 + index)))).set 13 (v 13)) xs = _
    rw [preserve (show v 12 = .lit (-addr size) from rfl),preserve (show v 10 = _ from h.target),
      preserve (show v 11 = .lit (-addr index) from rfl),
      preserve (show v 14 = .ptr (addr (j+4 + index)) from rfl),preserve rfl]

private theorem loop (h : Live s r w j size)
    (ready : (Loop.finishAligned 64).frame .tree s (j+4 + index) index size (s.regs 13) = s)
    (text : Text mask d (j+4) size) (free : Clear d j index) (short : index < size) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [47]) s := by
  have inside := text.inside
  have small := text.small
  let res := search d.text (Loop.split 64).test (j+4 + index) (size - index)
  have enough : res.bytes (size - index) ≤ size - index := bytes _ _ _
  have run := ByteScan.run (h:=mask) (d:=d) (j:=j+4 + index) (Loop.finishAligned 64)
    .tree s (s.regs 13) (Nat.add_sub_of_le (Nat.le_of_lt short)) (by omega) (by omega)
    text.small (by change _ ≤ d.size;omega) (by
      intro i lo hi
      change i < j+4 + index+res.bytes (size - index) at hi
      apply decide_eq_true
      have ok := text.free (i-(j+4)) (by omega)
      rwa [Nat.add_sub_of_le (show j+4 ≤ i by omega)] at ok)
  dsimp only at run
  rw [ready] at run
  change Family.run mask d (rv_pc% KA.memchrAligned [47]) s (res.blocks (size - index)) =
    some ((Loop.finishAligned 64).finish .tree s (j+4 + index) index size (size - index) res) at run
  have eq : marker d j size = (position res).map (index+·) := afterClear (Nat.le_of_lt short) free
  cases e : res with
  | hit i x =>
    rw [e] at eq run
    let t := ((Loop.finishAligned 64).finish .tree s (j+4 + index) index size (size - index) (.hit i x)).2
    have live : Live t r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    exact (tailHit live (index:=index + i) rfl eq).path run rfl
  | miss x =>
    rw [e] at eq run
    let t := ((Loop.finishAligned 64).finish .tree s (j+4 + index) index size (size - index) (.miss x)).2
    have live : Live t r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    exact (noHit live eq).path run rfl

theorem tail (h : Current s r w j size index)
    (text : Text mask d (j+4) size) (free : Clear d j index) (short : index ≤ size) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [43]) s := by
  have width : size < 2^64 := by have := text.inside;have := text.small;omega
  have go := test (d:=d) (mask:=mask) h width short
  by_cases eq : size = index
  · rw [ite_eq_left eq] at go
    exact (noHit h.toLive (by rw [eq];exact free)).step go rfl
  rw [ite_eq_right eq] at go
  obtain ⟨t,begin_,live,cs,frame⟩ := setup (d:=d) (mask:=mask) h
  exact ((loop live frame text free (by omega)).step begin_ cs).step go rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
