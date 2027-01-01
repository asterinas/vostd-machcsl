import M0.Certificates.Family.Queries.SkipEnter.Function.Spec
import M0.Certificates.Family.Queries.SkipEnter.Function.Body
import M0.Certificates.Family.Queries.SkipReturn.Recursion

/-! From the linked function entry to its actual return instruction.
The return address may belong to any caller. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word)
open SkipReturn (MaskLiteral Label Forest At Saved Protects body)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File} {s : Model} {sp cur : PAddr}
  {caller : Value} {c : SkipReturn.Caller} {j limit mid depth : Nat} {key : Fdt.Name}

namespace Function

variable {ra : PAddr}

theorem execute {enabled : Bool} (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size)
    (signed : limit < 2^63) (cap : Capacity d sp cur depth)
    (args : Input s sp cur ra j limit) (tree : Tree dt mask limit j mid depth key enabled)
    (parse : Properties.Parser d dt mask sp cur (s.regs.get 11) limit enabled)
    (levels : Properties.Levels d dt mask cur (s.regs.get 11) limit enabled sp depth) :
    ∃ n t, Family.run mask d KA.skipNode s n = some (jumpPc ra,t) ∧
      Result s t sp cur ra limit mid := by
  obtain ⟨atPos,props,children⟩ := tree.contents
  have entry : Entry s (sp+80) cur (s.regs.get 11) := ⟨args.stack,args.cursor,rfl⟩
  have saved : SkipReturn.Restored s sp (callerOf s ra) := ⟨args.ret,args.stack,rfl,rfl,rfl,rfl⟩
  obtain ⟨n,u,first,ready,slots,head,kept⟩ := opening src ro size cap.frame cap.prologue
    cap.order cap.layout cap.area entry saved args.pos tree.tag tree.name props parse children
  obtain ⟨m,t,rest,out,tail,last⟩ := children.execute src ro size signed cap.frame cap.layout
    cap.order cap.space slots levels ready
  refine ⟨n+m,t,?_,out,kept.trans last,head.trans tail⟩
  rw [run_split,first,Option.bind_some]
  exact rest

theorem run (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size)
    (signed : limit < 2^63) (cap : Capacity d sp cur depth)
    (args : Input s sp cur ra j limit) (tree : Tree dt mask limit j mid depth key) :
    ∃ n t, Family.run mask d KA.skipNode s n = some (jumpPc ra,t) ∧
      Result s t sp cur ra limit mid := by
  exact execute src ro size signed cap args tree (by intro bad;contradiction) .none

end Function

end M0.Runtime.Reloc.Family.Queries.SkipEnter
