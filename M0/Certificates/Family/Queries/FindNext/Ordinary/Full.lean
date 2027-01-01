import M0.Certificates.Family.Queries.FindNext.Ordinary.Calc
import M0.Certificates.Family.Queries.FindNext.Ordinary.Compare

/-! Full-name comparison before splitting at '@'. A bare query ignores the
result on the rejection path, but the caller uses it as a literal boolean. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open Allocation.Processors.Compare (narrowed)

def splitPC := rv_pc% KA.nodeFind [174]
def fullReturn := rv_pc% KA.nodeFind [172]

structure Splitting (s : Model) (w : Window) (j len size : Nat) : Prop extends Live s w j where
  info : Info s.cells w j len size
  flag : ∃ z, s.regs.get 26 = .lit z

private def fullCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [167],fullReturn]
private def resultCode := rv_sites% KA.snapshot [fullReturn,splitPC]

private theorem invoke (h : Choice s w j len size) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeFind [167]) s = some (KA.memcmp,t) ∧
      CompareCall t w j fullReturn ∧ Live t w j ∧ t.cells = s.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.ptr (addr (j+4)))
    let b := a.set 11 (.lit w.key.path)
    let c := b.set 12 (.lit w.key.width)
    let u := (c.set 1 (.lit ((rv_pc% KA.nodeFind [170])+0x5000))).set 1 (.lit fullReturn)
    refine ⟨⟨u,xs⟩,?_,⟨rfl,rfl,rfl,rfl⟩,⟨h.stack,h.out,h.cur,h.device,h.start⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.nodeFind [167]) ⟨r,xs⟩ fullCode = _
    unfold fullCode
    rw [move 10 24 (.ptr (addr (j+4))) h.ptr,
        move (r:=a) 11 26 (.lit w.key.path) h.key,
        load (r:=b) 12 2 72 (.lit w.key.width) h.stack h.info.key.width.load]
    rfl

private theorem flag (h : Live s w j) (ret : s.regs.get 10 = .lit p)
    (info : Info s.cells w j len size) :
    ∃ t, Family.step mask d fullReturn s = some (splitPC,t) ∧
      Splitting t w j len size ∧ t.cells = s.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.lit (narrowed p))
    let z : PAddr := if (narrowed p).ult 1 then 1 else 0
    refine ⟨⟨a.set 26 (.lit z),xs⟩,?_,⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,info,z,rfl⟩,rfl⟩
    change Family.sites mask d fullReturn ⟨r,xs⟩ resultCode = _
    unfold resultCode
    rw [alu 10 (.addiw 10 0) (.lit (narrowed p)) (sext ret),
      alu 26 (.sltiu 10 1) (.lit z) rfl]
    rfl

private theorem reset (s : Model) :
    Family.step mask d (rv_pc% KA.nodeFind [160]) s =
      some (splitPC,Model.mk (s.regs.set 26 (.lit 0)) s.cells) := by kernel_rfl

theorem full (h : Choice s w j len size) (key : Basic d w mask)
    (text : SkipEnter.Validate.Text mask d (j+4) size) :
    ∃ n t, Family.run mask d (selectPC w size) s n = some (splitPC,t) ∧
      Splitting t w j len size ∧ t.cells = s.cells := by
  unfold selectPC
  split
  · rename_i eq
    have enough : w.key.width.toNat ≤ size := by
      rw [←eq,addr,BitVec.toNat_ofNat]
      exact Nat.mod_le _ _
    obtain ⟨u,pre,call,live,cells⟩ := invoke (mask:=mask) (d:=d) h
    obtain ⟨n,t,path,ok,result,cs⟩ := compare call key live text enough
    have same := cs.trans cells
    obtain ⟨v,post,out,kept⟩ := flag (len:=len) (size:=size) (mask:=mask) (d:=d) ok result (by rw [same];exact h.info)
    refine ⟨n+1+1,v,?_,out,kept.trans same⟩
    rw [Family.run,pre,Option.bind_some,run_split,path,Option.bind_some,Family.run]
    change (Family.step mask d fullReturn t).bind _ = _
    rw [post];rfl
  refine ⟨1,⟨s.regs.set 26 (.lit 0),s.cells⟩,?_,
    ⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.info,0,rfl⟩,rfl⟩
  rw [Family.run,reset];rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
