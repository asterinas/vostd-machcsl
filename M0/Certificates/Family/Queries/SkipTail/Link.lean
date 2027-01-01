import M0.Certificates.Family.Queries.SkipTail.Child
import M0.Certificates.Family.Transport
import M0.DeviceTree.Arguments.ArgPath

/-! A preceding parser run supplies the actual call frame. Its length and
the positions of later nodes need no fixed route through skip_current_node. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

section
variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

variable {limit stop : Nat} {kind : Next}

def blocks (j stop : Nat) := 2*((stop-(j+4))/4)+6

/-- The first padded token is still in the DTB, including on this edge
from the recursive call. Its presence is checked by the machine loads. -/
theorem run (src : Source d dt) (frame : Frame d sp cur)
    (h : Returned d s sp cur j (limit-j)) (nop : Word dt mask j 4)
    (tail : Tail dt mask (j+4) stop kind) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ t, Family.run mask d afterChild s (blocks j stop) = some (kind.pc,t) ∧
      Result t sp cur stop (limit-stop-4) kind ∧
      High s.regs t.regs ∧ t.cells = written (saved s.cells cur (addr stop) (addr (limit-stop))) sp cur
        (addr (stop+4)) (addr (limit-stop-4)) (addr kind.tag) := by
  obtain ⟨u,read,ready,cells⟩ := inspect src h nop
  obtain ⟨v,path,done,stable,last⟩ := padded src frame ready tail room signed
  rw [cells] at last
  exact ⟨v,by rw [blocks,Family.run,read,Option.bind_some]; exact path,
    done,(High.step read (by kernel_rfl)).trans stable,last⟩

theorem append {c t : Cut} {m : Nat} (pre : Cut.advance d c m = some t)
    (pc : t.pc = afterChild) (src : Source d dt) (frame : Frame d sp cur)
    (h : Returned d t.model sp cur j (limit-j)) (nop : Word dt mask j 4)
    (tail : Tail dt mask (j+4) stop kind) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ q, Cut.advance d c (m+blocks j stop) = some q ∧
      q.pc = kind.pc ∧ Result q.model sp cur stop (limit-stop-4) kind := by
  obtain ⟨q,trace,post,_⟩ := run src frame h nop tail room signed
  have agreement : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨Cut.freeze kind.pc q,Cut.combine pre ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agreement.run_ok trace,Option.map_some]
  rw [Cut.thaw]
  exact post

end
section
variable {sp cur : PAddr} {mask : Mask} {dt : File} {j limit stop : Nat} {kind : Next}
local instance : Stack.Window := .whole

/-- Link the result to the real boot-argument query for arbitrary
placements. No certificate for the suffix is required. -/
theorem query [Board] {img : Image} {pa : PAddr} {fw m : Nat} {high : Bool} {t : Cut}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = afterChild) (frame : Frame (Reloc.Args.data img dt) sp cur)
    (h : Returned (Reloc.Args.data img dt) t.model sp cur j (limit-j))
    (nop : Word dt mask j 4) (tail : Tail dt mask (j+4) stop kind)
    (small : dt.size < 2^64) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ out, program.run i.config.ram KA.nodeFind (i.commonStart img) (m + blocks j stop) =
      some (kind.pc,out) ∧ out.regs.get 10 = addr (limit-stop-4) ∧
        out.regs.get 12 = addr kind.tag ∧ out.regs.get 13 = 0x02000000 ∧ out.regs.get 14 = kind.raw := by
  obtain ⟨q,path,exit,result⟩ := append pre pc ⟨rfl,rfl,small⟩ frame h nop tail room signed
  obtain ⟨e,u,trace,_,_⟩ := Reloc.Args.runTo i geom ok mapped path
  rw [exit] at trace
  refine ⟨_,trace,?_⟩
  simp only [Model.atFrame,Regs.eval_get,result.length,result.actual,result.expected,result.raw,
    Value.eval,and_self]

end
end M0.Runtime.Reloc.Family.Queries.SkipTail
