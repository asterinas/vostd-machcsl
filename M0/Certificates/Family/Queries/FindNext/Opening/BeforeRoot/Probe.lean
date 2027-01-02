import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Spec

/-! Check the merged first iteration and the repeated byte-wise tag
loads. The root's byte offset need not be the start of the structure. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def startCode := rv_sites% KA.snapshot [enter,advance]
private def probeCode := rv_sites% KA.snapshot [probe,advance]

macro "keep_scan" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro i a b c d e f g h j k m
   simp only [Regs.get,Regs.set,a,b,c,d,e,f,g,h,j,k,m,ite_false]))

omit [Stack.Window] in
theorem minus (room : 4 ≤ len) : addr len + (-4) = addr (len-4) := by
  simpa only [Nat.sub_add_cancel room] using SkipTail.cancel4 (len-4)

theorem prepare {cur : PAddr} (h : Start s cur start limit) (room : start+4 ≤ limit) :
    ∃ t, Family.step mask d enter s = Family.step mask d probe t ∧
      Scan t start start limit ∧ Stable s t := by
  cases s with
  | mk r cs =>
    let u := (r.set 16 (.lit 0)).set 13 (.ptr (addr start))
    let v := ((u.set 27 (.lit (addr (limit-start-4)))).set 14 (.lit 0x04000000)).set 15 (.lit 7)
    refine ⟨⟨v,cs⟩,?_,⟨h.total,rfl,rfl,rfl,rfl,?_,?_⟩,?_⟩
    · change Family.sites mask d enter ⟨r,cs⟩ startCode = _
      unfold startCode
      rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0,
        load (r:=r.set 16 (.lit 0)) 13 9 0 (.ptr (addr start)) h.cursor h.pos.ptr.load,
        assign (r:=u) (.simple (.addi 27 23 0xffc)) 27 (.lit (addr (limit-start-4)))
          (by rw [Regs.core,Regs.simple,show u.get 23 = _ from h.total,←minus (by omega : 4 ≤ limit-start)];rfl)]
      rfl
    · rw [Nat.sub_self]; exact h.width
    · rw [Nat.sub_self];rfl
    dsimp only [u,v]
    keep_scan

theorem read (src : Source d dt) (base : start ≤ j) (h : Scan s start j limit)
    (word : Word dt mask j k) (tag : k = 1 ∨ k = 4) :
    ∃ t, Family.step mask d probe s = some (if k = 4 then advance else check,t) ∧
      Seen t start j limit k ∧ Stable s t := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src s.cells word (by omega)
  have sum : addr start + addr (j-start) = addr j := by
    unfold addr
    rw [←BitVec.ofNat_add,Nat.add_sub_of_le base]
  cases s with
  | mk r cs =>
    let u := r.set 25 (.lit (addr (j-start)))
    let v := u.set 21 (.ptr (addr j))
    change ∃ t, Family.sites mask d probe ⟨r,cs⟩ probeCode = _ ∧ _
    unfold probeCode
    rw [move 25 16 (.lit (addr (j-start))) h.delta,
      assign (r:=u) (.simple (.add 21 13 16)) 21 (.ptr (addr j))
        (by rw [Regs.core,Regs.simple,show u.get 13 = _ from h.base,
          show u.get 16 = _ from h.delta,←sum];rfl),
      SkipEnter.byte .lbu 16 21 1 (.lit 0) one rfl,
      SkipEnter.byte .lbu 17 21 2 (.lit 0) two rfl,
      SkipEnter.byte .lb 5 21 3 (.lit (addr k)) three rfl,
      SkipEnter.byte .lbu 6 21 0 (.lit 0) zero rfl,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 17 0]
    rcases tag with rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 5 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 17 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x01000000,
        SkipEnter.Validate.branch .BNE 16 14 22 0x01000000 0x04000000 check advance rfl (by exact h.nop)]
      refine ⟨_,rfl,⟨⟨h.total,h.left,rfl,rfl⟩,h.base,h.nop,h.room,h.previous,rfl⟩,?_⟩
      dsimp only [u]
      keep_scan
    rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 5 0x04000000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 17 0x04000000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x04000000,
      SkipEnter.Validate.branch .BNE 16 14 22 0x04000000 0x04000000 check advance rfl (by exact h.nop)]
    refine ⟨_,rfl,⟨⟨h.total,h.left,rfl,rfl⟩,h.base,h.nop,h.room,h.previous,rfl⟩,?_⟩
    dsimp only [u]
    keep_scan

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
