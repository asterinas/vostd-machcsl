import M0.Certificates.Family.Queries.SkipProperty.Memory

/-! The 64-byte property frame and its length guard. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value} {abi : ABI}

private def code := rv_sites% KA.snapshot [KA.nodeProperty,rv_pc% KA.nodeProperty [8]]

structure Started (s : Model) (sp cur : PAddr) (abi : ABI) (len : Nat) : Prop where
  stack : s.regs.get 2 = .lit (frame sp)
  out : s.regs.get 10 = .lit (abi.out)
  cursor : s.regs.get 11 = .lit cur
  tree : s.regs.get 12 = .lit KA.deviceTree
  left : s.regs.get 14 = .lit (addr len)
  bound : s.regs.get 19 = abi.s3

theorem push (h : Call s sp cur abi)
    (pos : Position s.cells cur j len) (area : Area d sp cur abi)
    (room : 12 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d KA.nodeProperty s = some (rv_pc% KA.nodeProperty [8],t) ∧
      Started t sp cur abi len ∧ t.cells = spill s.cells sp abi := by
  have enough : bcond .BLTU (addr len) 4 = false := by
    simp only [bcond,BitVec.ult,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact decide_eq_false (by change ¬len < 4; omega)
  cases s with
  | mk r cs =>
    let a := r.set 2 (.lit (frame sp))
    let t := (a.set 14 (.lit (addr len))).set 13 (.lit 4)
    have dec (pc npc : PAddr) : r.core pc npc (.simple (.addi 2 2 0xfc0)) =
        Regs.write npc r 2 (some (.lit (frame sp))) := by
      rw [Regs.core,Regs.simple,show r.get 2 = .lit sp from h.stack]; rfl
    have stack : a.get 2 = .lit (frame sp) := rfl
    have held := area.streamLive pos
    refine ⟨⟨t,spill cs sp abi⟩,?_,⟨rfl,h.dst,h.cursorArg,h.callerArg,rfl,h.bound⟩,rfl⟩
    change Family.sites mask d KA.nodeProperty ⟨r,cs⟩ code = _
    unfold code
    rw [assign (.simple (.addi 2 2 0xfc0)) 2 (.lit (frame sp)) (dec _ _),
      storeStep (r := a) .sd 2 1 56 (.lit abi.ra) area.ra (by change (a.get 2).add _ = _; rw [stack]; rfl) h.ret,
      storeStep (r := a) .sd 2 8 48 abi.s0 area.s0 (by change (a.get 2).add _ = _; rw [stack]; rfl) h.s0,
      storeStep (r := a) .sd 2 9 40 abi.s1 area.s1 (by change (a.get 2).add _ = _; rw [stack]; rfl) h.s1,
      storeStep (r := a) .sd 2 18 32 abi.s2 area.s2 (by change (a.get 2).add _ = _; rw [stack]; rfl) h.s2]
    let rest := rv_sites% KA.snapshot [rv_pc% KA.nodeProperty [5],rv_pc% KA.nodeProperty [8]]
    change Family.sites mask d (rv_pc% KA.nodeProperty [5]) ⟨a,spill cs sp abi⟩ rest = _
    unfold rest
    rw [SkipEnter.load (r := a) 14 11 8 (.lit (addr len)) h.cursorArg held.left.load]
    change some ((if bcond .BLTU (addr len) 4 then (rv_pc% KA.nodeProperty [7])+382
      else rv_pc% KA.nodeProperty [8]),Model.mk t (spill cs sp abi)) = _
    rw [enough]; rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
