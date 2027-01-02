import M0.Certificates.Family.Queries.SkipFeature.Walk.Space
import M0.Certificates.Family.Queries.SkipFeature.Walk.Probe

/-! Consume NOPs in the shared iterator, then branch to the next child
or to the actual exit of extension initialization. -/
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
open SkipTail (add4 cancel4 storeStep Tail Next)
open SkipEnter.Validate (branch cmp)
open SkipReturn (assign)

private def ptrPC := rv_pc% KA.extensionInit [72]
private def backPC := rv_pc% KA.extensionInit [57]
private def test := rv_sites% KA.initSnapshot [nopPC,ptrPC]
private def bump := rv_sites% KA.initSnapshot [ptrPC,nodePC]
private def store := rv_sites% KA.initSnapshot [backPC,start]

private theorem back (s : Model) :
    Family.step mask d backPC s = Family.sites mask d backPC s store := by kernel_rfl

private theorem consumeNop (space : Space f d) (h : Input f s j (len+4))
    (width : len+4 < 2^64) :
    ∃ t, Family.run mask d nopPC s 3 = some (start,t) ∧ Input f t (j+4) len := by
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit (addr (len+4)))
    let b := a |>.set 11 (.ptr (addr j)) |>.set 11 (.ptr (addr (j+4)))
    let g := b.set 12 (.lit (addr len))
    let z := g |>.set 10 (.lit 0) |>.set 10 (.lit (-1))
    let t := z.set 10 (.lit (addr len))
    have pre : Family.step mask d nopPC ⟨r,cs⟩ = some (ptrPC,⟨a,cs⟩) := by
      have no : bcond .BLTU (addr (len+4)) (addr 4) = false := less (by omega) width
      change Family.sites mask d nopPC ⟨r,cs⟩ test = _
      unfold test
      rw [load 10 2 208 (.lit (addr (len+4))) h.stack h.pos.left.load,
        branch (r:=a) .BLTU 10 27 0x1fd6 (addr (len+4)) (addr 4)
          (rv_pc% KA.extensionInit [56]) ptrPC rfl h.nop,no]
      rfl
    have move : Family.step mask d ptrPC ⟨a,cs⟩ = some (backPC,⟨b,cs⟩) := by
      change Family.sites mask d ptrPC ⟨a,cs⟩ bump = _
      unfold bump
      rw [load (r:=a) 11 2 200 (.ptr (addr j)) h.stack h.pos.ptr.load,
        assign (.simple (.addi 11 11 4)) 11 (.ptr (addr (j+4))) (by rw [←add4];rfl)]
      rfl
    have copy (pc npc : PAddr) : z.core pc npc (.simple (.and 10 10 12)) =
        Regs.write npc z 10 (some (.lit (addr len))) := by
      rw [Regs.core,Regs.simple,show z.get 10 = .lit (BitVec.allOnes 64) from rfl,
        show z.get 12 = .lit (addr len) from rfl,Value.band,BitVec.allOnes_and]
    have update : Family.step mask d backPC ⟨b,cs⟩ =
        some (start,⟨t,positions f cs (j+4) len⟩) := by
      rw [back]
      unfold store
      rw [assign (.simple (.addi 12 10 0xffc)) 12 (.lit (addr len)) (by rw [←cancel4 len];rfl),
        cmp (r:=g) 10 10 12 (x:=addr (len+4)) (y:=addr len) rfl rfl,
        less (by omega) width,ite_eq_right (by decide : ¬false = true),
        assign (.simple (.addi 10 10 0xfff)) 10 (.lit (-1)),
        assign (.simple (.and 10 10 12)) 10 (.lit (addr len)) (copy _ _),
        storeStep (r:=t) .sd 2 11 200 (.ptr (addr (j+4))) space.ptr
          (by rw [show t.get 2 = .lit f.sp from h.stack];rfl) rfl,
        storeStep (r:=t) .sd 2 10 208 (.lit (addr len)) space.len
          (by rw [show t.get 2 = .lit f.sp from h.stack];rfl) rfl]
      rfl
    refine ⟨⟨t,positions f cs (j+4) len⟩,?_,⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,
      space.saved h.saved _ _,space.position _ _ _⟩⟩
    rw [Family.run,pre,Option.bind_some,Family.run,move,Option.bind_some,Family.run,update];rfl

def exitPC (kind : Next) := Probe.node.target kind.tag

theorem unpad {kind : Next} (src : Source d dt) (space : Space f d)
    (room : stop+4 ≤ limit) (small : limit < 2^64) (h : Input f s j (limit-j))
    (tags : Tail dt mask j stop kind) :
    ∃ n t, Family.run mask d start s n = some (exitPC kind,t) ∧ Input f t stop (limit-stop) := by
  induction tags generalizing s with
  | @last j kind word =>
    have token : kind.tag = 1 ∨ kind.tag = 2 ∨ kind.tag = 4 := by cases kind <;> decide
    obtain ⟨u,path,out⟩ := probe .nop h src (by omega) (by omega) word token
    have eq : Probe.nop.target kind.tag = nodePC := by cases kind <;> rfl
    rw [eq] at path
    obtain ⟨t,nextPath,done⟩ := probe .node out src (by omega) (by omega) word token
    refine ⟨5+5,t,?_,done⟩
    rw [run_split,show start = Probe.nop.entry from rfl,path,Option.bind_some]
    exact nextPath
  | @pad j stop kind word tail ih =>
    have lt := tail.ends
    obtain ⟨u,path,out⟩ := probe .nop h src (by omega) (by omega) word (by decide)
    have eq : limit-j = limit-(j+4)+4 := by omega
    rw [eq] at out
    obtain ⟨v,moved,input⟩ := consumeNop (mask:=mask) space out (by omega)
    obtain ⟨n,t,rest,done⟩ := ih room input
    refine ⟨5+3+n,t,?_,done⟩
    rw [run_split,run_split,show start = Probe.nop.entry from rfl,path,Option.bind_some]
    change ((Family.run mask d nopPC u 3).bind fun q => Family.run mask d q.1 q.2 n) = _
    rw [moved,Option.bind_some]
    exact rest

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
