import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Spec

/-! Invoke core::str::from_utf8 on the two payload words of the actual
property result. The adapter keeps its link register above the output. -/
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

open SkipEnter (load move)
open SkipTail (storeStep)
open SkipReturn (assign)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

private def saved (f : Frame) (cs : Cells) :=
  (Cell.mk (offset (f.base+24)) 8 (.lit f.ret)).put cs
private def pre := rv_sites% KA.initSnapshot [KA.nodeString,validated]
private def enter := rv_sites% KA.initSnapshot [rv_pc% KA.nodeString [2],validated]
private def tag := rv_sites% KA.initSnapshot [validated,rv_pc% KA.nodeString [9]]
private def init := rv_sites% KA.initSnapshot [setup,dropPC]

private theorem call (h : Input f s j len) (space : Space f d) :
    ∃ t, Family.step mask d KA.nodeString s = some (KA.fromUtf8,t) ∧
      Args t f.base f.base validated j len ∧ Live f s.regs t := by
  cases s with
  | mk r cs =>
    let a := r.set 2 (.lit f.base)
    let b := a |>.set 11 (.ptr (addr j)) |>.set 12 (.lit (addr len))
    let t := b |>.set 10 (.lit f.base) |>.set 1 (.lit ((rv_pc% KA.nodeString [5])+0x4000))
      |>.set 1 (.lit validated)
    have slots (p : PAddr) (lo : f.top ≤ offset p) {v : Value} (old : Slot cs p v) :
        Slot (saved f cs) p v := by
      apply old.put
      rw [Cell.disjoint,Bool.or_eq_true]
      exact .inl (decide_eq_true (Nat.le_trans space.below lo))
    have base : (r.get 2).add (.lit (-32)) = some (.lit f.base) := by
      rw [show r.get 2 = .lit f.sp from h.stack];rfl
    refine ⟨⟨t,saved f cs⟩,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,
      ⟨⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,
        M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf space.ra⟩⟩
    change Family.sites mask d KA.nodeString ⟨r,cs⟩ pre = _
    unfold pre
    rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 0xfe0 (.lit f.base) base,
      storeStep (r:=a) .sd 2 1 24 (.lit f.ret) space.ra rfl h.ret]
    change Family.sites mask d (rv_pc% KA.nodeString [2]) ⟨a,saved f cs⟩ enter = _
    unfold enter
    rw [load (r:=a) 11 10 16 (.ptr (addr j)) h.arg (slots _ space.start h.ptr).load,
      load (r:=a.set 11 (.ptr (addr j))) 12 10 24 (.lit (addr len)) h.arg (slots _ space.finish h.size).load,
      move (r:=b) 10 2 (.lit f.base) rfl]
    rfl

private theorem ready (h : Live f r s) (ok : Success s t f.base f.base (f.base+24) j len) :
    ∃ u, Family.run mask d validated t 2 = some (loopPC,u) ∧ Loop f r u j len := by
  cases t with
  | mk q cs =>
    let a := q.set 10 (.lit 0)
    let b := a |>.set 10 (.ptr (addr j)) |>.set 14 (.lit (addr len)) |>.set 12 (.lit (-64))
    have someValue : Family.step mask d validated ⟨q,cs⟩ = some (setup,⟨a,cs⟩) := by
      change Family.sites mask d validated ⟨q,cs⟩ tag = _
      unfold tag
      rw [load 10 2 0 (.lit 0) ok.stack (by
        change fetch d cs .ld (.lit (f.base+0#64)) = _
        rw [BitVec.add_zero];exact ok.tag.load)]
      rfl
    have found : Family.step mask d setup ⟨a,cs⟩ = some (loopPC,⟨b,cs⟩) := by
      change Family.sites mask d setup ⟨a,cs⟩ init = _
      unfold init
      rw [load (r:=a) 10 2 8 (.ptr (addr j)) ok.stack ok.ptr.load,
        load (r:=a.set 10 (.ptr (addr j))) 14 2 16 (.lit (addr len)) ok.stack ok.sizeSlot.load]
      rfl
    have high : High s.regs b := ⟨ok.s4,ok.s5,ok.s6,ok.s7,ok.s8,ok.s9,ok.s10,ok.s11⟩
    refine ⟨⟨b,cs⟩,?_,⟨⟨⟨ok.s0.trans h.s0,ok.s1.trans h.s1,ok.s2.trans h.s2,ok.s3.trans h.s3,
      h.high.trans high⟩,ok.stack,ok.above _ _ (Nat.le_refl _) h.saved⟩,rfl,rfl⟩⟩
    rw [Family.run,someValue,Option.bind_some,Family.run,found];rfl

theorem validate (h : Input f s j len) (space : Space f d) (text : Text mask d j len) :
    ∃ n t, Family.run mask d KA.nodeString s n = some (loopPC,t) ∧ Loop f s.regs t j len := by
  obtain ⟨u,pre,args,live⟩ := call (mask:=mask) h space
  obtain ⟨m,v,path,ok⟩ := SkipEnter.Validate.check args space.area text
  obtain ⟨t,post,out⟩ := ready (mask:=mask) (d:=d) live ok
  refine ⟨(m+2)+1,t,?_,out⟩
  rw [Family.run,pre,Option.bind_some,run_split,path,Option.bind_some]
  exact post

end M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
