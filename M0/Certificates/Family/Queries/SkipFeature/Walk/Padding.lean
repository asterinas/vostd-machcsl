import M0.Certificates.Family.Queries.SkipFeature.Walk.Width

/-! Zero through three bytes of padding. Both branches produce the same
property cursor, with address and remaining length rounded together. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipEnter.Validate (branch cmp)
open SkipReturn (assign)

private def usePad := rv_pc% KA.extensionInit [128]
private def test := rv_sites% KA.initSnapshot [pad,rv_pc% KA.extensionInit [126]]
private def advance := rv_sites% KA.initSnapshot [usePad,invoke]

private theorem padding (h : Partial f s j len n) (width : len < 2^64)
    (room : Fdt.align4 (n+1) ≤ len) (misaligned : remainder n ≠ 0) :
    ∃ t, Family.run mask d pad s 2 = some (invoke,t) ∧ Ready f t j len n := by
  let extra := 4-remainder n
  have bound : remainder n ≤ 4 := by unfold remainder; omega
  have size : n+1+extra = Fdt.align4 (n+1) := by
    unfold extra
    unfold remainder at *
    unfold Fdt.align4; omega
  have fits : extra ≤ len-(n+1) := by omega
  have small : len-(n+1) < 2^64 := by omega
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit (addr extra))
    have amount (pc npc : PAddr) : r.core pc npc (.simple (.sub 10 27 10)) =
        Regs.write npc r 10 (some (.lit (addr extra))) := by
      rw [Regs.core,Regs.simple,show r.get 27 = .lit (addr 4) from h.nop,
        show r.get 10 = .lit (addr (remainder n)) from h.rest,Value.sub,diff bound]
    have enter : Family.step mask d pad ⟨r,cs⟩ = some (usePad,⟨a,cs⟩) := by
      change Family.sites mask d pad ⟨r,cs⟩ test = _
      unfold test
      rw [assign (.simple (.sub 10 27 10)) 10 (.lit (addr extra)) (amount _ _),
        branch (r:=a) .BGEU 25 10 8 (addr (len-(n+1))) (addr extra) usePad (rv_pc% KA.extensionInit [126])
          h.left rfl,enough fits small]
      rfl
    let b := a.set 21 (.ptr (addr (j+4+Fdt.align4 (n+1))))
    let g := b.set 10 (.lit (addr (len-Fdt.align4 (n+1))))
    let z := g |>.set 11 (.lit 0) |>.set 11 (.lit (-1))
    let t := z.set 25 (.lit (addr (len-Fdt.align4 (n+1))))
    have inc (pc npc : PAddr) : a.core pc npc (.simple (.add 21 21 10)) =
        Regs.write npc a 21 (some (.ptr (addr (j+4+Fdt.align4 (n+1))))) := by
      rw [Regs.core,Regs.simple,show a.get 21 = .ptr (addr (j+4+(n+1))) from h.ptr,
        show a.get 10 = .lit (addr extra) from rfl,Value.add,plus,Nat.add_assoc (j+4),size]
    have sub (pc npc : PAddr) : b.core pc npc (.simple (.sub 10 25 10)) =
        Regs.write npc b 10 (some (.lit (addr (len-Fdt.align4 (n+1))))) := by
      rw [Regs.core,Regs.simple,show b.get 25 = .lit (addr (len-(n+1))) from h.left,
        show b.get 10 = .lit (addr extra) from rfl,Value.sub,diff fits,Nat.sub_sub,size]
    have copy (pc npc : PAddr) : z.core pc npc (.simple (.and 25 11 10)) =
        Regs.write npc z 25 (some (.lit (addr (len-Fdt.align4 (n+1))))) := by
      rw [Regs.core,Regs.simple,show z.get 11 = .lit (BitVec.allOnes 64) from rfl,
        show z.get 10 = .lit (addr (len-Fdt.align4 (n+1))) from rfl,Value.band,BitVec.allOnes_and]
    have spent : Family.step mask d usePad ⟨a,cs⟩ = some (invoke,⟨t,cs⟩) := by
      change Family.sites mask d usePad ⟨a,cs⟩ advance = _
      unfold advance
      rw [assign (.simple (.add 21 21 10)) 21 (.ptr (addr (j+4+Fdt.align4 (n+1)))) (inc _ _),
        assign (.simple (.sub 10 25 10)) 10 (.lit (addr (len-Fdt.align4 (n+1)))) (sub _ _),
        cmp (r:=g) 11 25 10 (x:=addr (len-(n+1))) (y:=addr (len-Fdt.align4 (n+1))) h.left rfl,
        less (by omega) small,ite_eq_right (by decide : ¬false = true),
        assign (.simple (.addi 11 11 0xfff)) 11 (.lit (-1)),
        assign (.simple (.and 25 11 10)) 25 (.lit (addr (len-Fdt.align4 (n+1)))) (copy _ _)]
      rfl
    refine ⟨⟨t,cs⟩,?_,⟨⟨⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩,
      h.whole,h.orig⟩,h.text,h.count,rfl,rfl⟩⟩
    rw [Family.run,enter,Option.bind_some,Family.run,spent];rfl

theorem align (h : Named f s j len n) (small : j+4 < 2^32)
    (width : len < 2^64) (room : Fdt.align4 (n+1) ≤ len) :
    ∃ m t, Family.run mask d checked s m = some (invoke,t) ∧ Ready f t j len n := by
  obtain ⟨t,path,out⟩ := consume (mask:=mask) (d:=d) h small width
    (by unfold Fdt.align4 at room; omega)
  unfold aligned at path
  split at path
  · rename_i exactWidth
    have size : Fdt.align4 (n+1) = n+1 := by
      unfold remainder at exactWidth; unfold Fdt.align4; omega
    exact ⟨3,t,path,⟨out.toOpened,out.text,out.count,by rw [size];exact out.ptr,
      by rw [size];exact out.left⟩⟩
  rename_i misaligned
  obtain ⟨u,rest,done⟩ := padding (mask:=mask) (d:=d) out width room misaligned
  refine ⟨3+2,u,?_,done⟩
  rw [run_split,path,Option.bind_some]
  exact rest

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
