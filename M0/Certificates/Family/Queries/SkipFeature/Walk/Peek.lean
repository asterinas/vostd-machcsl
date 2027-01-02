import M0.Certificates.Family.Queries.SkipFeature.Walk.Arithmetic

/-! Both inlined iterator probes call the same peek_u32 helper. Its tag
load is big endian and leaves both words of the cursor untouched. -/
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

open SkipEnter (byte load)
open SkipEnter.Validate (branch)

private def bytesPC := rv_pc% KA.peekU32 [3]
private def nextPC := rv_pc% KA.peekU32 [17]
private def retPC := rv_pc% KA.peekU32 [16]
private def pre := rv_sites% KA.initSnapshot [KA.peekU32,bytesPC]
private def read := rv_sites% KA.initSnapshot [bytesPC,nextPC]
private def leave := rv_sites% KA.initSnapshot [retPC,nextPC]

private theorem ret (ra : r.get 1 = .lit a) :
    Family.sites mask d retPC ⟨r,cs⟩ leave = some (jumpPc a,⟨r,cs⟩) := by
  unfold leave
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d retPC nextPC ⟨r,cs⟩ (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ra]
  change some (jumpPc (a+0#64),Model.mk r cs) = _
  rw [BitVec.add_zero]

theorem peek (h : Input f s j len) (ptr : s.regs.get 10 = .lit f.cur)
    (ra : s.regs.get 1 = .lit a) (src : Source d dt) (room : 4 ≤ len) (small : len < 2^64)
    (word : Word dt mask j k) (token : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.run mask d KA.peekU32 s 2 = some (jumpPc a,t) ∧ Input f t j len ∧
      t.regs.get 10 = .lit 1 ∧ t.regs.get 11 = .lit (addr k) := by
  cases s with
  | mk r cs =>
    let b := r |>.set 11 (.lit (addr len)) |>.set 12 (.lit 4)
    have p : Slot cs (f.cur+0) (.ptr (addr j)) := by
      rw [show f.cur+(0:PAddr) = f.cur from BitVec.add_zero _];exact h.pos.ptr
    have l : Slot cs (f.cur+8) (.lit (addr len)) := by
      rw [Frame.cur,BitVec.add_assoc,show (200:PAddr)+8 = 208 by decide];exact h.pos.left
    have guardOK : Family.step mask d KA.peekU32 ⟨r,cs⟩ = some (bytesPC,⟨b,cs⟩) := by
      have no : bcond .BLTU (addr len) (addr 4) = false := less room small
      change Family.sites mask d KA.peekU32 ⟨r,cs⟩ pre = _
      unfold pre
      rw [load 11 10 8 (.lit (addr len)) ptr l.load,
        SkipReturn.assign (.simple (.addi 12 0 4)) 12 (.lit 4),
        branch (r:=b) .BLTU 11 12 44 (addr len) (addr 4) nextPC bytesPC rfl rfl,no]
      rfl
    obtain ⟨one,two,three,zero⟩ := SkipTail.bytes src cs word token
    let e := b.set 10 (.ptr (addr j))
    let g := e |>.set 11 (.lit 0) |>.set 12 (.lit (addr k)) |>.set 13 (.lit 0) |>.set 10 (.lit 0)
    let z := g |>.set 12 (.lit (addr k)) |>.set 11 (.lit 0) |>.set 10 (.lit 0) |>.set 13 (.lit 0)
    let t := z |>.set 11 (.lit (addr k)) |>.set 10 (.lit 0) |>.set 11 (.lit (addr k)) |>.set 10 (.lit 1)
    have step : Family.step mask d bytesPC ⟨b,cs⟩ = some (jumpPc a,⟨t,cs⟩) := by
      have endAt := ret (mask:=mask) (d:=d) (cs:=cs) (r:=t) (a:=a) ra
      change Family.sites mask d bytesPC ⟨b,cs⟩ read = _
      unfold read
      rw [load (r:=b) 10 10 0 (.ptr (addr j)) ptr p.load,
        byte (r:=e) (p:=addr j) .lbu 11 10 2 (.lit 0) two rfl,
        byte (r:=e.set 11 (.lit 0)) (p:=addr j) .lb 12 10 3 (.lit (addr k)) three rfl,
        byte (r:=(e.set 11 (.lit 0)).set 12 (.lit (addr k))) (p:=addr j)
          .lbu 13 10 0 (.lit 0) zero rfl,
        byte (r:=((e.set 11 (.lit 0)).set 12 (.lit (addr k))).set 13 (.lit 0)) (p:=addr j)
          .lbu 10 10 1 (.lit 0) one rfl]
      rcases token with rfl|rfl|rfl <;> exact endAt
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩,rfl,rfl⟩
    rw [Family.run,guardOK,Option.bind_some,Family.run,step];rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
