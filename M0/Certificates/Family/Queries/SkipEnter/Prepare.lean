import M0.Certificates.Family.Queries.SkipEnter.Decode
import M0.Certificates.Family.Queries.ByteScan.Link

/-! The name loop counts down from zero. Its bound is the negative of
the stream length after removing BEGIN_NODE. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open ByteScan (Loop)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def pre := rv_sites% KA.snapshot [beforeName,setup]
private def init := rv_sites% KA.snapshot [setup,rv_pc% KA.skipNode [42]]

private theorem count (r : Regs) (x : r.get 10 = .lit (addr (len+4))) (pos : 0 < len)
    (small : len < 2^64) :
    Family.step mask d beforeName ⟨r,cs⟩ = some (setup,⟨r.set 19 (.lit (addr len)),cs⟩) := by
  change Family.sites mask d beforeName ⟨r,cs⟩ pre = _
  unfold pre
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  have run : act d beforeName (rv_pc% KA.skipNode [36]) ⟨r,cs⟩
      (.core (.simple (.addi 19 10 0xffc))) = some (rv_pc% KA.skipNode [36],
        ⟨r.set 19 (.lit (addr len)),cs⟩) := by
    simp only [act,Regs.core,Regs.simple,Regs.write,x,Value.add,
      Option.bind_some,Value.force_eq]
    change some (_,Model.mk (r.set 19 (.lit (addr (len+4)+(-4)))) cs) = _
    rw [cancel4]
  change (act d beforeName (rv_pc% KA.skipNode [36]) ⟨r,cs⟩
      (.core (.simple (.addi 19 10 0xffc)))).bind _ = _
  rw [run,Option.bind_some]
  have nz : (addr len == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have bad := congrArg BitVec.toNat eq
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at bad
    exact (Nat.ne_of_gt pos) bad
  change some ((if addr len == 0 then rv_pc% KA.skipNode [47] else setup),
    Model.mk (r.set 19 (.lit (addr len))) cs) = _
  rw [nz]
  rfl

private theorem start (r : Regs) (x : r.get 10 = .lit (addr (len+4))) (y : r.get 18 = .ptr (addr j)) :
    ∃ u, Family.step mask d setup ⟨r,cs⟩ =
        some (Loop.skip.start,Loop.skip.frame .tree ⟨u,cs⟩ (j+4) 0 len (u.get 13)) ∧
      u.get 2 = r.get 2 ∧ u.get 8 = r.get 8 ∧ u.get 9 = r.get 9 ∧
      u.get 18 = .ptr (addr (j+4)) ∧ u.get 19 = r.get 19 := by
  let a := (r.set 11 (.lit 0)).set 18 (.ptr (addr (j+4)))
  let b := a.set 12 (.lit 4)
  let u := (b.set 10 (.lit (Node.Name.count len))).set 12 (.ptr (addr (j+4)))
  have eq : Loop.skip.frame .tree ⟨u,cs⟩ (j+4) 0 len (u.get 13) = ⟨u,cs⟩ := by
    change Model.mk ((((u.set 10 (.lit (Node.Name.count len))).set 11 (.lit 0)).set 12
      (.ptr (addr (j+4)))).set 13 (u.get 13)) cs = _
    rw [ByteScan.preserve (r := u) (by rfl),ByteScan.preserve (r := u) (by rfl),
      ByteScan.preserve (r := u) (by rfl),ByteScan.preserve (r := u) (by rfl)]
  have adv : ((r.set 11 (.lit 0)).get 18).add (.lit ((4#12).signExtend 64)) = some (.ptr (addr (j+4))) := by
    change (r.get 18).add _ = _
    rw [y,← add4]
    rfl
  have sub : act d (rv_pc% KA.skipNode [40]) (rv_pc% KA.skipNode [41]) ⟨b,cs⟩
      (.core (.simple (.sub 10 12 10))) = some (rv_pc% KA.skipNode [41],
        ⟨b.set 10 (.lit (Node.Name.count len)),cs⟩) := by
    have ten : b.get 10 = .lit (addr (len+4)) := x
    have twelve : b.get 12 = .lit 4 := rfl
    simp only [act,Regs.core,Regs.simple,Regs.write,ten,twelve,Value.sub,
      Option.bind_some,Value.force_eq]
    have math : (4:PAddr) - addr (len+4) = Node.Name.count len := by
      rw [← add4]
      change (4:PAddr) - (addr len + 4) = -addr len
      rw [BitVec.add_comm (addr len),← BitVec.sub_sub,BitVec.sub_self,BitVec.zero_sub]
    rw [math]
    rfl
  refine ⟨u,?_,rfl,rfl,rfl,rfl,rfl⟩
  rw [eq]
  change Family.sites mask d setup ⟨r,cs⟩ init = _
  unfold init
  rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.Nop.addStep 18 4 (.ptr (addr (j+4))) adv,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 4,
    Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.skipNode [40]) (rv_pc% KA.skipNode [41]) ⟨b,cs⟩
      (.core (.simple (.sub 10 12 10)))).bind _ = _
  rw [sub,Option.bind_some,move 12 18 (.ptr (addr (j+4))) (by rfl)]
  rfl

theorem prepare (h : Parent s sp cur caller) (x : s.regs.get 10 = .lit (addr (len+4)))
    (y : s.regs.get 18 = .ptr (addr j)) (pos : 0 < len) (small : len < 2^64) :
    ∃ u, Family.run mask d beforeName s 2 =
        some (Loop.skip.start,Loop.skip.frame .tree ⟨u,s.cells⟩ (j+4) 0 len (u.get 13)) ∧
      Parent ⟨u,s.cells⟩ sp cur caller ∧ u.get 18 = .ptr (addr (j+4)) ∧ u.get 19 = .lit (addr len) ∧
      High s.regs u := by
  cases s with
  | mk r cs =>
    obtain ⟨u,step,a,b,c,e,f⟩ := start (mask := mask) (d := d) (cs := cs) (j := j)
      (len := len) (r.set 19 (.lit (addr len))) x y
    have above : High r (r.set 19 (.lit (addr len))) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨u,?_,⟨a.trans h.stack,b.trans h.cursor,c.trans h.arg⟩,e,f,
      (above.trans (High.step step (by kernel_rfl))).trans (by constructor <;> rfl)⟩
    rw [Family.run,count r x pos small,Option.bind_some,Family.run,step,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipEnter
