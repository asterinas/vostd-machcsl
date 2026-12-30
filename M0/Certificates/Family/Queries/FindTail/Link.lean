import M0.Certificates.Family.Queries.FindTail.Proof
import M0.Certificates.Family.Transport
import M0.DeviceTree.Arguments.ArgPath

/-! Append the miss path to a checked prefix of arbitrary length. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

section
variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

theorem append {c t : Cut} {m : Nat} (pre : Cut.advance d c m = some t)
    (pc : t.pc = inspect) (src : Source d dt) (frm : Frame d cur out)
    (h : Input d t.model cur out j (limit-j)) (tag : Word dt mask j 4)
    (tail : Tail dt mask (j+4) stop .child) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ q, Cut.advance d c (m+blocks j stop) = some q ∧
      q.pc = restore ∧ Result t.model q.model cur out stop limit := by
  obtain ⟨q,path,done⟩ := run src frm h tag tail room signed
  have agreement : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨Cut.freeze restore q,Cut.combine pre ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agreement.run_ok path,Option.map_some]
  rw [Cut.thaw]
  exact done

end

section
local instance : Stack.Window := .whole

/-- Interpret the miss on the boot stack. The zero word is the return slot
of find_node at this point. Register a0 still holds the remaining length. -/
theorem query [Board] {img : Image} {pa cur out : PAddr} {fw m j limit stop : Nat}
    {dt : File} {mask : Mask} {high : Bool} {t : Cut}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = inspect) (frm : Frame (Reloc.Args.data img dt) cur out)
    (h : Input (Reloc.Args.data img dt) t.model cur out j (limit-j))
    (tag : Word dt mask j 4) (tail : Tail dt mask (j+4) stop .child)
    (small : dt.size < 2^64) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ r st, program.run i.config.ram KA.nodeFind (i.commonStart img) (m+blocks j stop) =
      some (restore,⟨r,Reloc.Args.memory i img st⟩) ∧
      r.get 10 = addr (limit-(stop+4)) ∧ r.get 14 = 0x01000000 ∧ read st (offset out) 8 = 0 := by
  obtain ⟨q,path,exit,result⟩ := append pre pc ⟨rfl,rfl,small⟩ frm h tag tail room signed
  obtain ⟨e,u,trace,_,mem⟩ := Reloc.Args.runTo i geom ok mapped path
  rw [exit] at trace
  refine ⟨q.model.regs.eval e,u,trace,?_,?_,?_⟩
  · simp only [Regs.eval_get,result.left,Value.eval]
  · simp only [Regs.eval_get,result.child,Value.eval]
  have zero : lookup (offset (out+0)) 8 q.model.cells = some (.lit 0) := by
    rw [result.cells,written,Cell.put,lookup,ite_eq_left ⟨rfl,rfl⟩]
  have got := mem.lookup zero
  rw [show out+(0:PAddr) = out from BitVec.add_zero out,trunc8] at got
  exact got

end

end M0.Runtime.Reloc.Family.Queries.FindTail
