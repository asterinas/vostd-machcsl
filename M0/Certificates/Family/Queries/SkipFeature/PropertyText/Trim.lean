import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Spec

/-! Reverse traversal of an ASCII property. Each zero byte shortens the
slice by one. The nonzero branch returns the previous length. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter.Validate (Args Success Text)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc : PAddr} {v : Value}
  {j len n k : Nat}

open SkipEnter (move byte)
open SkipEnter.Validate (branch)
open SkipReturn (assign)
open private M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate.read from M0.Certificates.Family.Queries.SkipEnter.Validate.Lead

def after (x : BitVec 8) := if x = 0 then loopPC else exitPC

private def guardCode := rv_sites% KA.initSnapshot [loopPC,readPC]
private def readCode := rv_sites% KA.initSnapshot [readPC,rv_pc% KA.nodeString [25]]
private def dropCode := rv_sites% KA.initSnapshot [dropPC,loopPC]

private theorem nonempty (h : Loop f r s j (k+1)) (small : k+1 < 2^64) :
    Family.step mask d loopPC s = some (readPC,s) := by
  have nz : addr (k+1) ≠ 0#64 := by
    intro eq
    have size := SkipProperty.num small
    rw [eq] at size
    exact Nat.succ_ne_zero k size.symm
  have no : bcond .BEQ (addr (k+1)) 0 = false := by simp [bcond,nz]
  change Family.sites mask d loopPC s guardCode = _
  unfold guardCode
  rw [branch .BEQ 14 0 0x74 (addr (k+1)) 0 emptyPC readPC h.len rfl,no]
  rfl

private def pos (j k : Nat) := addr j + addr k

private theorem prev (j k : Nat) : pos j (k+1) + (-1) = pos j k := by
  have unit : addr (k+1) = addr k + 1 := by unfold addr; rw [BitVec.ofNat_add]; rfl
  unfold pos
  rw [unit,BitVec.add_assoc,BitVec.add_assoc,
    show (1:PAddr)+(-1) = 0#64 by decide,BitVec.add_zero]

private theorem branchByte (x : BitVec 8) :
    (if bcond .BNE (x.signExtend 64) 0 then exitPC else loopPC) = after x := by
  have result : ∀ y : BitVec 8, bcond .BNE (y.signExtend 64) 0 = decide (y ≠ 0) := by
    decide +kernel
  rw [result]
  by_cases eq : x = 0 <;> simp [eq,after]

private theorem readLast (h : Loop f r s j (k+1)) (text : Text mask d j len) (hi : k < len) :
    ∃ t, Family.step mask d readPC s = some (dropPC,t) ∧ Live f r t ∧
      t.regs.get 10 = .ptr (addr j) ∧ t.regs.get 11 = .lit (addr (k+1)) ∧
      t.regs.get 13 = .lit ((d.text (j + k)).signExtend 64) ∧
      t.regs.get 14 = .ptr (pos j (k+1)) := by
  cases s with
  | mk q cs =>
    let a := q.set 11 (.lit (addr (k+1)))
    let b := a.set 14 (.ptr (pos j (k+1)))
    let v := (d.text (j + k)).signExtend 64
    let t := b.set 13 (.lit v)
    have ptr (pc npc : PAddr) : a.core pc npc (.simple (.add 14 14 10)) =
        Regs.write npc a 14 (some (.ptr (pos j (k+1)))) := by
      rw [Regs.core,Regs.simple,show a.get 14 = .lit (addr (k+1)) from h.len,
        show a.get 10 = .ptr (addr j) from h.ptr,Value.add,pos,BitVec.add_comm (addr (k+1))]
    have value : Nop.byte mask d cs .lb (pos j (k+1)+(-1)) (.lit v) := by
      rw [prev,← show pos j k + (0:PAddr) = pos j k from BitVec.add_zero _]
      exact M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate.read text hi
    have yes : bcond .BGE v 0 = true := by
      have no : bcond .BLT v 0 = false := Ascii.nonnegative (text.ascii k hi)
      simpa [bcond] using no
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.s0,h.s1,h.s2,h.s3,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      h.sp,h.saved⟩,h.ptr,rfl,rfl,rfl⟩
    change Family.sites mask d readPC ⟨q,cs⟩ readCode = _
    unfold readCode
    rw [move 11 14 (.lit (addr (k+1))) h.len,
      assign (.simple (.add 14 14 10)) 14 (.ptr (pos j (k+1))) (ptr _ _),
      byte (r:=b) (p:=pos j (k+1)) .lb 13 14 0xfff (.lit v) value rfl,
      branch (r:=t) .BGE 13 0 0x1ff0 v 0 dropPC (rv_pc% KA.nodeString [25]) rfl rfl,yes]
    rfl

theorem consume (h : Loop f r s j (k+1)) (text : Text mask d j len) (hi : k < len) :
    ∃ t, Family.run mask d loopPC s 3 = some (after (d.text (j + k)),t) ∧
      Loop f r t j k ∧ t.regs.get 11 = .lit (addr (k+1)) := by
  have size := text.inside
  have small := text.small
  obtain ⟨⟨q,cs⟩,seen,live,ptr,width,raw,address⟩ := readLast h text hi
  let a := q.set 14 (.ptr (pos j k))
  let t := a.set 14 (.lit (addr k))
  have last : Family.step mask d dropPC ⟨q,cs⟩ = some (after (d.text (j + k)),⟨t,cs⟩) := by
    have dec (pc npc : PAddr) : q.core pc npc (.simple (.addi 14 14 0xfff)) =
        Regs.write npc q 14 (some (.ptr (pos j k))) := by
      rw [Regs.core,Regs.simple,show q.get 14 = .ptr (pos j (k+1)) from address,Value.add,
        ←prev j k]; rfl
    have shrunk (pc npc : PAddr) : a.core pc npc (.simple (.sub 14 14 10)) =
        Regs.write npc a 14 (some (.lit (addr k))) := by
      rw [Regs.core,Regs.simple,show a.get 14 = .ptr (pos j k) from rfl,
        show a.get 10 = .ptr (addr j) from ptr,Value.sub,pos,BitVec.add_comm (addr j),BitVec.add_sub_cancel]
    change Family.sites mask d dropPC ⟨q,cs⟩ dropCode = _
    unfold dropCode
    rw [assign (.simple (.addi 14 14 0xfff)) 14 (.ptr (pos j k)) (dec _ _),
      assign (.simple (.sub 14 14 10)) 14 (.lit (addr k)) (shrunk _ _),
      branch (r:=t) .BNE 13 0 0x1fec ((d.text (j + k)).signExtend 64) 0 exitPC loopPC raw rfl,
      branchByte]
  refine ⟨⟨t,cs⟩,?_,⟨⟨⟨live.s0,live.s1,live.s2,live.s3,
    live.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,live.sp,live.saved⟩,ptr,rfl⟩,width⟩
  rw [Family.run,nonempty h (by omega),Option.bind_some,Family.run,seen,
    Option.bind_some,Family.run,last];rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
