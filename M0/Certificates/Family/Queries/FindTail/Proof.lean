import M0.Certificates.Family.Queries.FindTail.Inspect
import M0.Certificates.Family.Queries.FindTail.Store
import M0.Certificates.Family.Queries.Cost

/-! A NOP before BEGIN_NODE causes find_node to consume the child token
and return a null result. Only the padding and the tag must be known. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

def blocks (j stop : Nat) := 3 + (2*((stop-(j+4))/4)+1) + 5

theorem run {kind : SkipTail.Next} (src : Source d dt) (frm : Frame d cur out)
    (h : Input d s cur out j (limit-j)) (tag : Word dt mask j 4)
    (tail : Tail dt mask (j+4) stop kind) (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ t, Family.run mask d inspect s (blocks j stop) =
      some (restore,t) ∧ Result s t cur out stop limit kind := by
  have le := tail.ends.1
  obtain ⟨t,prep,ptr,ret,stack⟩ := start src h tag (by omega) signed
  obtain ⟨u,body,kept⟩ := scan src tail room signed t s.cells
  rw [show limit-(j+4)+4 = limit-j by omega] at body
  have same : Kept s.regs u kind :=
    ⟨kept.1.trans (ret.trans h.result.symm),kept.2.1.trans (ptr.trans h.ptr.symm),kept.2.2.1,kept.2.2.2.trans stack⟩
  rw [blocks,run_split,run_split,prep,Option.bind_some,body,Option.bind_some]
  exact finish frm h same room

/-- Reaching the root close after the last sibling can take the direct
END_NODE path or scan any positive number of padding tokens. -/
theorem exhausted (src : Source d dt) (frm : Frame d cur out)
    (h : Input d s cur out j (limit-j)) (tail : Tail dt mask j stop .endNode)
    (room : stop+4 ≤ limit) (signed : limit < 2^63) :
    ∃ n t padded, Family.run mask d inspect s n = some (restore,t) ∧
      Result s t cur out stop limit .endNode padded := by
  cases tail with
  | last tag =>
    obtain ⟨r,path,ptr,ret,stack,len,pos,word⟩ := direct src h tag
    obtain ⟨u,rest,res⟩ := finishAt (mask := mask) (kind := .endNode) (padded := false)
      (s := s) frm ptr ret stack word pos len room
    refine ⟨2+4,u,false,?_,res⟩
    rw [run_split,path,Option.bind_some]
    exact rest
  | pad token more =>
    obtain ⟨t,path,res⟩ := run src frm h token more room signed
    exact ⟨_,t,true,path,res⟩

end M0.Runtime.Reloc.Family.Queries.FindTail
