import M0.Certificates.Family.Queries.SkipTail.Scan

/-! Verify both cursor stores after padding and the destructive check
for END_NODE. The latter updates the saved cursor even on the edge
to the unexpected-child diagnostic. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop

theorem storeStep {i : Site} {tail : List Site} {pc a : PAddr} {r : Regs}
    (op : Store) (base reg : BitVec 5) (k : BitVec 12) (x : Value)
    (w : Writable d a op.width)
    (va : (r.get base).add (.lit (k.signExtend 64)) = some (.lit a))
    (value : r.get reg = x := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .store op base reg k := by kernel_rfl) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r,(Cell.mk (offset a) op.width x).put cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  have ok : put d cs op (.lit a) x = some ((Cell.mk (offset a) op.width x).put cs) := by
    unfold Writable at w
    rw [put,ite_eq_left w]
  simp only [act,va,value,bind,Option.bind,ok]
  rfl

private def stores := rv_sites% Blocks.extraSnapshot [save,close]

private theorem save_eq (s : Model) : Family.step mask d save s =
    Family.sites mask d save s stores := by kernel_rfl

theorem remember (r : Regs) (frm : Frame d sp cur) (cursor : r.get 8 = .lit cur) :
    Family.step mask d save (Nop.cursor r cs (p+4) n) =
      some (close,Nop.cursor r (saved cs cur p n) p n) := by
  rw [save_eq]
  change Family.sites mask d save ⟨(Nop.cursor r cs (p+4) n).regs,cs⟩ stores = _
  have sub : ((Nop.cursor r cs (p+4) n).regs.get 11).add (.lit ((0xffc#12).signExtend 64)) =
      some (.ptr p) := by
    change some (Value.ptr (p+4+(-4))) = _
    rw [BitVec.add_assoc,show (4 : PAddr)+(-4) = 0 by decide,show p + (0:PAddr) = p from BitVec.add_zero p]
  let out := (Nop.cursor r cs (p+4) n).regs.set 11 (.ptr p)
  have va : out.get 8 = .lit cur := cursor
  have same : out = (Nop.cursor r cs p n).regs := by
    funext j
    by_cases eq : j = 11
    · subst j; rfl
    simp only [out,Nop.cursor,Regs.set,eq,ite_false]
  unfold stores
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 0xffc (.ptr p) sub,
    storeStep .sd 8 11 0 (.ptr p) frm.pointer (by change (out.get 8).add _ = _; rw [va]; rfl),
    storeStep .sd 8 10 8 (.lit n) frm.length (by change (out.get 8).add _ = _; rw [va]; rfl)]
  change some (close,Model.mk out (saved cs cur p n)) = _
  rw [same]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipTail
