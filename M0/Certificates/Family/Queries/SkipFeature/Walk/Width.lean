import M0.Certificates.Family.Queries.SkipFeature.Walk.Arithmetic

/-! The checked, non-null string is retained for matching a child stem.
The first subtraction includes its terminating NUL. -/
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

open SkipEnter (load move)
open SkipEnter.Validate (branch cmp)
open SkipReturn (assign)

def pad := rv_pc% KA.extensionInit [124]
private def enter := rv_pc% KA.extensionInit [103]
private def spend := rv_pc% KA.extensionInit [116]
private def pre := rv_sites% KA.initSnapshot [enter,rv_pc% KA.extensionInit [108]]
private def full := rv_sites% KA.initSnapshot [spend,pad]

def remainder (n : Nat) := (n+1)%4

structure Sized (f : Frame) (s : Model) (j len n : Nat) : Prop extends Opened f s j len where
  text : s.regs.get 18 = .ptr (addr (j+4))
  count : s.regs.get 19 = .lit (addr n)

structure Partial (f : Frame) (s : Model) (j len n : Nat) : Prop extends Sized f s j len n where
  ptr : s.regs.get 21 = .ptr (addr (j+4+(n+1)))
  left : s.regs.get 25 = .lit (addr (len-(n+1)))
  rest : s.regs.get 10 = .lit (addr (remainder n))

private theorem measure (h : Named f s j len n) (small : j+4 < 2^32)
    (width : len < 2^64) (room : n+1 ≤ len) :
    ∃ t, Family.run mask d checked s 2 = some (spend,t) ∧ Sized f t j len n ∧
      t.regs.get 10 = .lit (addr (n+1)) ∧ t.regs.get 11 = .lit (addr len) := by
  cases s with
  | mk r cs =>
    have go : Family.step mask d checked ⟨r,cs⟩ = some (enter,⟨r,cs⟩) := by
      change Family.sites mask d checked ⟨r,cs⟩ (rv_sites% KA.initSnapshot [checked,enter]) = _
      rw [nonNull 0x5ba enter h.text small]
    let a := r |>.set 18 (.ptr (addr (j+4))) |>.set 19 (.lit (addr n))
    let b := a |>.set 11 (.lit (addr len)) |>.set 10 (.lit (addr (n+1)))
    have test : Family.step mask d enter ⟨r,cs⟩ = some (spend,⟨b,cs⟩) := by
      change Family.sites mask d enter ⟨r,cs⟩ pre = _
      unfold pre
      rw [move 18 10 (.ptr (addr (j+4))) h.text,
        move (r:=r.set 18 (.ptr (addr (j+4)))) 19 11 (.lit (addr n)) h.count,
        load (r:=a) 11 2 208 (.lit (addr len)) h.stack h.pos.left.load,
        assign (.simple (.addi 10 19 1)) 10 (.lit (addr (n+1))) (by rw [←plus]; rfl),
        branch (r:=b) .BGEU 11 10 26 (addr len) (addr (n+1)) spend (rv_pc% KA.extensionInit [108])
          rfl rfl,enough room width]
      rfl
    refine ⟨⟨b,cs⟩,?_,⟨⟨⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩,
      h.whole,h.orig⟩,rfl,rfl⟩,rfl,rfl⟩
    rw [Family.run,go,Option.bind_some,Family.run,test];rfl

private theorem low (small : n+1 < 2^64) : (addr (n+1) &&& 3) = addr (remainder n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,SkipProperty.num small,SkipProperty.num (by unfold remainder; omega)]
  exact Nat.and_two_pow_sub_one_eq_mod (n+1) 2

def aligned (n : Nat) := if remainder n = 0 then invoke else pad

private theorem checkRem (i : Nat) (bound : i < 4) :
    bcond .BEQ (addr i) 0 = decide (i = 0) := by
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases' with rfl|rfl|rfl|rfl <;> rfl

theorem consume (h : Named f s j len n) (small : j+4 < 2^32)
    (width : len < 2^64) (room : n+1 ≤ len) :
    ∃ t, Family.run mask d checked s 3 = some (aligned n,t) ∧ Partial f t j len n := by
  obtain ⟨⟨r,cs⟩,pre,sized,count,left⟩ := measure (mask:=mask) (d:=d) h small width room
  let a := r.set 21 (.ptr (addr (j+4)))
  let b := a.set 21 (.ptr (addr (j+4+(n+1))))
  let g := b.set 12 (.lit (addr (len-(n+1))))
  let z := g |>.set 11 (.lit 0) |>.set 11 (.lit (-1)) |>.set 10 (.lit (addr (remainder n)))
  let t := z.set 25 (.lit (addr (len-(n+1))))
  have inc (pc npc : PAddr) : a.core pc npc (.simple (.add 21 21 10)) =
      Regs.write npc a 21 (some (.ptr (addr (j+4+(n+1))))) := by
    rw [Regs.core,Regs.simple,show a.get 21 = .ptr (addr (j+4)) from rfl,
      show a.get 10 = .lit (addr (n+1)) from count,Value.add,plus]
  have sub (pc npc : PAddr) : b.core pc npc (.simple (.sub 12 11 10)) =
      Regs.write npc b 12 (some (.lit (addr (len-(n+1))))) := by
    rw [Regs.core,Regs.simple,show b.get 11 = .lit (addr len) from left,
      show b.get 10 = .lit (addr (n+1)) from count,Value.sub,diff room]
  have copy (pc npc : PAddr) : z.core pc npc (.simple (.and 25 11 12)) =
      Regs.write npc z 25 (some (.lit (addr (len-(n+1))))) := by
    rw [Regs.core,Regs.simple,show z.get 11 = .lit (BitVec.allOnes 64) from rfl,
      show z.get 12 = .lit (addr (len-(n+1))) from rfl,Value.band,BitVec.allOnes_and]
  have step : Family.step mask d spend ⟨r,cs⟩ = some (aligned n,⟨t,cs⟩) := by
    change Family.sites mask d spend ⟨r,cs⟩ full = _
    unfold full
    rw [load 21 2 200 (.ptr (addr (j+4))) sized.stack sized.pos.ptr.load,
      assign (.simple (.add 21 21 10)) 21 (.ptr (addr (j+4+(n+1)))) (inc _ _),
      assign (.simple (.sub 12 11 10)) 12 (.lit (addr (len-(n+1)))) (sub _ _),
      cmp (r:=g) 11 11 12 (x:=addr len) (y:=addr (len-(n+1))) left rfl,
      less (by omega) width,ite_eq_right (by decide : ¬false = true),
      assign (.simple (.addi 11 11 0xfff)) 11 (.lit (-1)),
      assign (.andi 10 10 3) 10 (.lit (addr (remainder n))) (by
        rw [Regs.core,show ((g.set 11 (.lit 0)).set 11 (.lit (-1))).get 10 =
          .lit (addr (n+1)) from count,Value.band]
        rw [←low (show n+1 < 2^64 by omega)];rfl),
      assign (.simple (.and 25 11 12)) 25 (.lit (addr (len-(n+1)))) (copy _ _),
      branch (r:=t) .BEQ 10 0 30 (addr (remainder n)) 0 invoke pad rfl rfl,
      checkRem _ (by unfold remainder;omega)]
    simp only [decide_eq_true_eq,aligned]
  refine ⟨⟨t,cs⟩,?_,⟨⟨⟨⟨⟨sized.stack,sized.cursor,sized.beginTag,sized.nop⟩,sized.saved,
    sized.pos⟩,sized.whole,sized.orig⟩,sized.text,sized.count⟩,rfl,rfl,rfl⟩⟩
  rw [show 3 = 2+1 by decide,run_split,pre,Option.bind_some,Family.run,step]; rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
