import M0.Certificates.Family.Queries.SkipEnter.Push

/-! Read and save a BEGIN_NODE token, checking the linked tag branch. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def code := rv_sites% KA.snapshot [readTag,beforeName]

private theorem code_eq (s : Model) : Family.step mask d readTag s =
    Family.sites mask d readTag s code := by kernel_rfl

private theorem store (r : Regs) (frm : Frame d sp) (stack : r.get 2 = .lit sp)
    (value : r.get 11 = .lit 1) (tag : r.get 13 = .lit 0x01000000)
    (cmp : r.get 12 = .lit 0x01000000) :
    Family.sites mask d (rv_pc% KA.skipNode [33]) ⟨r,cs⟩
      (rv_sites% KA.snapshot [rv_pc% KA.skipNode [33],beforeName]) =
      some (beforeName,⟨r,tagged cs sp⟩) := by
  rw [storeStep .sw 2 11 8 (.lit 1) frm.tag (by rw [stack];rfl) value]
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.skipNode [34]) beforeName ⟨r,tagged cs sp⟩
    (.core (.simple (.branch .BNE 13 12 470)))).bind _ = _
  simp only [act,Regs.core,Regs.simple,tag,cmp]
  rfl

theorem decode (src : Source d dt) (tag : Word dt mask j 1) (frm : Frame d sp)
    (stack : s.regs.get 2 = .lit sp) (cursor : s.regs.get 8 = .lit cur)
    (arg : s.regs.get 11 = caller)
    (ptr : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j))) :
    ∃ t, Family.step mask d readTag s = some (beforeName,t) ∧
      Parent t sp cur caller ∧ t.regs.get 10 = s.regs.get 10 ∧
      t.regs.get 18 = .ptr (addr j) ∧ t.cells = tagged s.cells sp := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytes src s.cells tag (.inl rfl)
  cases s with
  | mk r cs =>
    rw [code_eq]
    unfold code
    rw [move 9 11 caller arg,load (r := r.set 9 caller) 18 8 0 (.ptr (addr j)) cursor ptr,
      byte .lbu 11 18 2 (.lit 0) two,byte .lb 12 18 3 (.lit 1) three,
      byte .lbu 13 18 1 (.lit 0) one,byte .lbu 14 18 0 (.lit 0) zero]
    rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x01000000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 65536,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 65280,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 1,M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 1,M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 1,M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 1,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0x01000000]
    refine ⟨_,store _ frm ?_ rfl rfl rfl,⟨stack,cursor,rfl⟩,rfl,rfl,rfl⟩
    exact stack

end M0.Runtime.Reloc.Family.Queries.SkipEnter
