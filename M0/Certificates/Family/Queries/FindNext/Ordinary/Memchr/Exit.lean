import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Spec

/-! Both byte loops return to the same split iterator, with the
option tag in a0 and an absolute index in a1 on the success branch. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


private def returnCode := rv_sites% KA.snapshot [ret,rv_pc% KA.splitNext [51]]

private theorem miss (h : Live s r w j size)
    (result : s.regs.get 10 = .lit 0) (none : marker d j size = .none) :
    Complete mask d w r j size ret s := by
  cases s with
  | mk u xs =>
    let t := Model.mk (u.set 10 (.lit 0)) xs
    refine ⟨2,t,?_,?_,rfl⟩
    · have flag : u.get 10 = .lit 0 := result
      have step : Family.step mask d ret ⟨u,xs⟩ = some (rv_pc% KA.splitNext [51],t) := by
        change Family.sites mask d ret ⟨u,xs⟩ returnCode = _
        unfold returnCode
        rw [writeReg 10 (.andi 10 10 1) (.lit 0)
          (by intros;rw [Regs.core,flag];rfl)]
        rfl
      rw [none,Family.run,step,Option.bind_some]
      rfl
    · exact ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,by intro i eq; rw [none] at eq;contradiction⟩

private theorem hit (h : Live s r w j size)
    (result : s.regs.get 10 = .lit 1) (value : s.regs.get 11 = .lit (addr index))
    (match_ : marker d j size = some index) : Complete mask d w r j size ret s := by
  cases s with
  | mk u xs =>
    let t := Model.mk (u.set 10 (.lit 1)) xs
    refine ⟨1,t,?_,?_,rfl⟩
    · have flag : u.get 10 = .lit 1 := result
      have step : Family.step mask d ret ⟨u,xs⟩ = some (rv_pc% KA.splitNext [53],t) := by
        change Family.sites mask d ret ⟨u,xs⟩ returnCode = _
        unfold returnCode
        rw [writeReg 10 (.andi 10 10 1) (.lit 1)
          (by intros;rw [Regs.core,flag];rfl)]
        rfl
      rw [match_,Family.run,step]
      rfl
    · exact ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,by intro i eq; rw [match_] at eq;cases eq;exact value⟩

private def noHitCode := rv_sites% KA.snapshot
  [rv_pc% KA.memchrAligned [52],rv_pc% KA.memchrAligned [54]]

theorem noHit (h : Live s r w j size) (none : marker d j size = .none) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [52]) s := by
  cases s with
  | mk u xs =>
    let v := u.set 10 (.lit 0)
    have live : Live ⟨v,xs⟩ r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    refine (miss live rfl none).step ?_ rfl
    change Family.sites mask d (rv_pc% KA.memchrAligned [52]) ⟨u,xs⟩ noHitCode = _
    unfold noHitCode
    rw [writeReg 10 (.simple (.addi 10 0 0)) (.lit 0) (by intros;rfl)]
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.memchrAligned [53]) (rv_pc% KA.memchrAligned [54]) ⟨v,xs⟩
      (.core (.jalr 0 1 0))).bind _ = _
    have ra : v.get 1 = .lit ret := live.ra
    simp only [act,Regs.core,ra]
    rfl

private def tailHitCode := rv_sites% KA.snapshot
  [rv_pc% KA.memchrAligned [54],rv_pc% KA.memchrAligned [57]]

theorem tailHit (h : Live s r w j size)
    (value : s.regs.get 11 = .lit (-addr index)) (match_ : marker d j size = some index) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [54]) s := by
  cases s with
  | mk u xs =>
    let v := (u.set 11 (.lit (addr index))).set 10 (.lit 1)
    have live : Live ⟨v,xs⟩ r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    refine (hit live rfl rfl match_).step ?_ rfl
    change Family.sites mask d (rv_pc% KA.memchrAligned [54]) ⟨u,xs⟩ tailHitCode = _
    unfold tailHitCode
    have idx : u.get 11 = .lit (-addr index) := value
    rw [writeReg 11 (.simple (.sub 11 0 11)) (.lit (addr index)) (r:=u) (by
      intros;rw [Regs.core,Regs.simple,idx,show u.get 0 = .lit 0 from rfl,Value.sub,
        show (0:PAddr)- -addr index = addr index from (BitVec.zero_sub _).trans BitVec.neg_neg])]
    rw [writeReg 10 (.simple (.addi 10 0 1)) (.lit 1) (by intros;rfl)]
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.memchrAligned [56]) (rv_pc% KA.memchrAligned [57]) ⟨v,xs⟩
      (.core (.jalr 0 1 0))).bind _ = _
    have ra : v.get 1 = .lit ret := live.ra
    simp only [act,Regs.core,ra]
    rfl

private def headHitCode := rv_sites% KA.initSnapshot
  [rv_pc% KA.memchrAligned [57],rv_pc% KA.memchrAligned [60]]

theorem headHit (h : Live s r w j size)
    (value : s.regs.get 14 = .lit (-addr index)) (match_ : marker d j size = some index) :
    Complete mask d w r j size (rv_pc% KA.memchrAligned [57]) s := by
  cases s with
  | mk u xs =>
    let v := (u.set 11 (.lit (addr index))).set 10 (.lit 1)
    have live : Live ⟨v,xs⟩ r w j size := ⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩
    refine (hit live rfl rfl match_).step ?_ rfl
    change Family.sites mask d (rv_pc% KA.memchrAligned [57]) ⟨u,xs⟩ headHitCode = _
    unfold headHitCode
    have idx : u.get 14 = .lit (-addr index) := value
    rw [writeReg 11 (.simple (.sub 11 0 14)) (.lit (addr index)) (r:=u) (by
      intros;rw [Regs.core,Regs.simple,idx,show u.get 0 = .lit 0 from rfl,Value.sub,
        show (0:PAddr)- -addr index = addr index from (BitVec.zero_sub _).trans BitVec.neg_neg])]
    rw [writeReg 10 (.simple (.addi 10 0 1)) (.lit 1) (by intros;rfl)]
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.memchrAligned [59]) (rv_pc% KA.memchrAligned [60]) ⟨v,xs⟩
      (.core (.jalr 0 1 0))).bind _ = _
    have ra : v.get 1 = .lit ret := live.ra
    simp only [act,Regs.core,ra]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
