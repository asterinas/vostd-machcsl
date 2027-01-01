import M0.Certificates.Family.Queries.FindNext.Ordinary.Choose

/-! A same-length stem is rejected precisely on the nonzero branch of
the second memcmp. The guard uses the relocated bytes and no stored trace. -/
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
open SkipEnter.Validate (branch)

def mismatch (d : Data) (w : Window) (j n : Nat) :=
  w.key.width != addr n || narrowed (difference d w j) != 0

private def after := rv_pc% KA.nodeFind [198]
private def testRet := rv_pc% KA.nodeFind [226]
private def callCode := rv_sites% KA.snapshot [testBytes,after]
private def flagCode := rv_sites% KA.snapshot [after,rv_pc% KA.nodeFind [200]]
private def testCode := rv_sites% KA.snapshot [testRet,rewind]

private theorem call (h : Selected s w j len size n) :
    ∃ t, Family.step mask d testBytes s = some (KA.memcmp,t) ∧
      CompareCall t w j after ∧ Live t w j ∧ t.cells = s.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 12 (.lit w.key.width)
    let b := a.set 11 (.lit w.key.path)
    let t := (b.set 1 (.lit ((rv_pc% KA.nodeFind [196])+0x5000))).set 1 (.lit after)
    refine ⟨⟨t,xs⟩,?_,⟨rfl,h.ptr,rfl,rfl⟩,⟨h.stack,h.out,h.cur,h.device,h.start⟩,rfl⟩
    change Family.sites mask d testBytes ⟨r,xs⟩ callCode = _
    unfold callCode
    rw [move 12 24 (.lit w.key.width) h.width,
      load (r:=a) 11 2 64 (.lit w.key.path) h.stack h.info.key.path.load]
    rfl

private theorem bare (h : Live s w j) (data : Info s.cells w j len size) :
    Family.step mask d after s =
      some (testRet,Model.mk (s.regs.set 11 (.lit 0)) s.cells) := by
  cases s with
  | mk r xs =>
    change Family.sites mask d after ⟨r,xs⟩ flagCode = _
    unfold flagCode
    rw [load 11 2 24 (.lit 0) h.stack data.plain.load]
    rfl

private theorem branchOut (h : Live s w j) (data : Info s.cells w j len size)
    (result : s.regs.get 10 = .lit p) (diff : narrowed p ≠ 0) :
    ∃ t, Family.run mask d after s 2 = some (rewind,t) ∧ Live t w j ∧ t.cells = s.cells := by
  let a := s.regs.set 11 (.lit 0)
  let b := a.set 10 (.lit (narrowed p))
  let t := b.set 13 (.lit (addr (width size)))
  refine ⟨⟨t,s.cells⟩,?_,⟨h.stack,h.out,h.cur,h.device,h.start⟩,rfl⟩
  rw [Family.run,bare h data,Option.bind_some,Family.run]
  have out : Family.sites mask d testRet ⟨a,s.cells⟩ testCode = some (rewind,Model.mk t s.cells) := by
    unfold testCode
    rw [alu (r:=a) 10 (.addiw 10 0) (.lit (narrowed p)) (sext (r:=a) result),
      load (r:=b) 13 2 32 (.lit (addr (width size))) h.stack data.aligned.load,
      branch (r:=t) .BEQ 10 0 0x1fca (narrowed p) 0 (rv_pc% KA.nodeFind [207]) rewind rfl rfl]
    simp only [bcond,beq_iff_eq,ite_eq_right diff]
  change (Family.sites mask d testRet ⟨a,s.cells⟩ testCode).bind _ = _
  rw [out];rfl

theorem reject (h : Selected s w j len size n) (key : Basic d w mask)
    (text : SkipEnter.Validate.Text mask d (j+4) size) (room : n ≤ size)
    (no : mismatch d w j n = true) :
    ∃ m t, Family.run mask d (checkPC w n) s m = some (rewind,t) ∧ Live t w j ∧ t.cells = s.cells := by
  unfold checkPC
  split
  · rename_i eq
    have enough : w.key.width.toNat ≤ size := by
      rw [eq,addr,BitVec.toNat_ofNat]
      exact Nat.le_trans (Nat.mod_le _ _) room
    have diff : narrowed (difference d w j) ≠ 0 := by
      simpa [mismatch,eq] using no
    obtain ⟨a,pre,args,live,cs⟩ := call (mask:=mask) (d:=d) h
    obtain ⟨m,t,path,ok,result,cells⟩ := compare args key live text enough
    change Family.run mask d KA.memcmp a m = some (after,t) at path
    have same := cells.trans cs
    have data : Info t.cells w j len size := by rw [same];exact h.info
    obtain ⟨u,finish,out,kept⟩ := branchOut (mask:=mask) (d:=d) ok data result diff
    refine ⟨m+2+1,u,?_,out,kept.trans same⟩
    rw [Family.run,pre,Option.bind_some,run_split,path,Option.bind_some]
    exact finish
  obtain ⟨t,path,out,kept⟩ := wrongLength (mask:=mask) (d:=d) h
  exact ⟨1,t,by rw [Family.run,path];rfl,out,kept⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
