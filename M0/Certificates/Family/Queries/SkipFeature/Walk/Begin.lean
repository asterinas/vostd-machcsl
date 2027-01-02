import M0.Certificates.Family.Queries.SkipFeature.Walk.Space
import M0.Certificates.Family.Queries.SkipFeature.Walk.Arithmetic

/-! Read the original position at BEGIN_NODE and pass the rest of the
structure block to the linked C string helper. -/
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

open SkipEnter (load)
open SkipEnter.Validate (branch cmp)
open SkipTail (storeStep add4 cancel4)
open SkipReturn (assign)

private def continuePC := rv_pc% KA.extensionInit [87]
private def first := rv_sites% KA.initSnapshot [opened,rv_pc% KA.extensionInit [85]]
private def stores := rv_sites% KA.initSnapshot [continuePC,scanned]

structure StartName (f : Frame) (s : Model) (j len : Nat) : Prop extends Opened f s j len where
  ra : s.regs.get 1 = .lit scanned
  text : s.regs.get 10 = .ptr (addr (j+4))
  count : s.regs.get 11 = .lit (addr len)

theorem beginName (h : Input f s j (len+4)) (space : Space f d) (small : len+4 < 2^64) :
    ∃ t, Family.run mask d opened s 2 = some (KA.cstrNew,t) ∧ StartName f t j len := by
  cases s with
  | mk r cs =>
    let a := r |>.set 22 (.lit (addr (len+4))) |>.set 24 (.ptr (addr j))
    let b := a |>.set 10 (.ptr (addr (j+4))) |>.set 11 (.lit (addr len))
    let g := b |>.set 12 (.lit 0) |>.set 12 (.lit (-1))
    let z := g |>.set 11 (.lit (addr len))
    let t := z |>.set 1 (.lit ((rv_pc% KA.extensionInit [94])+0x1f000)) |>.set 1 (.lit scanned)
    have enter : Family.step mask d opened ⟨r,cs⟩ = some (continuePC,⟨a,cs⟩) := by
      change Family.sites mask d opened ⟨r,cs⟩ first = _
      unfold first
      rw [load 22 2 208 (.lit (addr (len+4))) h.stack h.pos.left.load,
        load (r:=r.set 22 (.lit (addr (len+4)))) 24 2 200 (.ptr (addr j)) h.stack h.pos.ptr.load,
        branch (r:=a) .BGEU 22 27 8 (addr (len+4)) (addr 4) continuePC (rv_pc% KA.extensionInit [85])
          rfl h.nop,enough (by omega) small]
      rfl
    have maskLen (pc npc : PAddr) : g.core pc npc (.simple (.and 11 11 12)) =
        Regs.write npc g 11 (some (.lit (addr len))) := by
      rw [Regs.core,Regs.simple,show g.get 11 = .lit (addr len) from rfl,
        show g.get 12 = .lit (BitVec.allOnes 64) from rfl,Value.band,BitVec.and_allOnes]
    have store : Family.step mask d continuePC ⟨a,cs⟩ =
        some (KA.cstrNew,⟨t,positions f cs (j+4) len⟩) := by
      change Family.sites mask d continuePC ⟨a,cs⟩ stores = _
      unfold stores
      rw [assign (.simple (.addi 10 24 4)) 10 (.ptr (addr (j+4))) (by rw [←add4];rfl),
        assign (.simple (.addi 11 22 0xffc)) 11 (.lit (addr len)) (by rw [←cancel4 len];rfl),
        cmp (r:=b) 12 22 11 (x:=addr (len+4)) (y:=addr len) rfl rfl,
        less (by omega) small,ite_eq_right (by decide : ¬false = true),
        assign (.simple (.addi 12 12 0xfff)) 12 (.lit (-1)),
        assign (.simple (.and 11 11 12)) 11 (.lit (addr len)) (maskLen _ _),
        storeStep (r:=z) .sd 2 10 200 (.ptr (addr (j+4))) space.ptr
          (by rw [show z.get 2 = .lit f.sp from h.stack];rfl) rfl,
        storeStep (r:=z) .sd 2 11 208 (.lit (addr len)) space.len
          (by rw [show z.get 2 = .lit f.sp from h.stack];rfl) rfl]
      rfl
    refine ⟨⟨t,positions f cs (j+4) len⟩,?_,⟨⟨⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,space.saved h.saved _ _,
      space.position _ _ _⟩,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    rw [Family.run,enter,Option.bind_some,Family.run,store]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
