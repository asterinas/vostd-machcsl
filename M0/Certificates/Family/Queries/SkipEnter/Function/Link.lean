import M0.Certificates.Family.Queries.SkipEnter.Properties.Args
import M0.Certificates.Family.Transport
import M0.DeviceTree.Arguments.ArgPath

/-! Return to a caller in the linked argument query. The cursor's
two machine words denote the relocated next token and the remaining
structure bytes, and the caller frame has been restored. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word)
open SkipReturn (MaskLiteral Label Forest At Saved Protects body)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable {mask : Mask} {d : Data} {dt : File} {s : Model} {sp cur : PAddr}
  {caller : Value} {c : SkipReturn.Caller} {j limit mid depth : Nat} {key : Fdt.Name}

namespace Function
variable {ra : PAddr} {enabled : Bool}

theorem append [Stack.Window] {c t : Cut} {m : Nat}
    (pre : Cut.advance d c m = some t) (pc : t.pc = KA.skipNode)
    (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size) (signed : limit < 2^63)
    (cap : Capacity d sp cur depth) (args : Input t.model sp cur ra j limit)
    (tree : Tree dt mask limit j mid depth key enabled)
    (scratch : enabled = true → SkipProperty.Descriptor d dt ∧
      t.model.regs.get 11 = .lit KA.deviceTree ∧ Properties.Storage d sp cur ∧
      Properties.Frames d cur sp depth := by intro h;contradiction) :
    ∃ n q, Cut.advance d c (m+n) = some q ∧ q.pc = jumpPc ra ∧
      Result t.model q.model sp cur ra limit mid := by
  have exec : ∃ n q, Family.run mask d KA.skipNode t.model n = some (jumpPc ra,q) ∧
      Result t.model q sp cur ra limit mid := by
    cases enabled with
    | false => exact run src ro size signed cap args tree
    | true =>
      obtain ⟨desc,caller,storage,frames⟩ := scratch rfl
      exact Properties.run src ro desc size signed cap args caller tree storage frames
  obtain ⟨n,q,body,out⟩ := exec
  have agreement : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨n,Cut.freeze (jumpPc ra) q,Cut.combine pre ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agreement.run_ok body,Option.map_some]
  rw [Cut.thaw]
  exact out

section
local instance whole : Stack.Window := .whole

/-- A complete machine call, including the relocated cursor and the enclosing stack. -/
def Reached [Board] {pa : PAddr} {fw : Nat}
    (i : Runtime.Input machine dt pa fw) (image : Image) (s : Model)
    (m : Nat) (sp cur ra : PAddr) (limit mid : Nat) : Prop :=
    ∃ n q e st, Cut.advance (Reloc.Args.data image dt) (Reloc.Args.start dt) (m+n) = some q ∧
      Result s q.model sp cur ra limit mid ∧
      program.run i.config.ram KA.nodeFind (i.commonStart image) (m+n) =
        some (jumpPc ra,q.model.atFrame e st (Reloc.Args.memory i image)) ∧
      (q.model.regs.eval e).get 2 = sp+80 ∧
      read st (offset cur) 8 = e.base + SkipTail.addr (mid+4) ∧
      read st (offset (cur+8)) 8 = SkipTail.addr (limit-mid-4)

theorem query [Board] {img : Image} {pa : PAddr} {fw m : Nat} {high : Bool} {t : Cut}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = KA.skipNode) (ro : MaskLiteral (Reloc.Args.data img dt)) (small : dt.size < 2^64)
    (size : limit ≤ dt.size) (signed : limit < 2^63)
    (cap : Capacity (Reloc.Args.data img dt) sp cur depth)
    (args : Input t.model sp cur ra j limit) (tree : Tree dt mask limit j mid depth key enabled)
    (scratch : enabled = true → t.model.regs.get 11 = .lit KA.deviceTree ∧
      Properties.Storage (Reloc.Args.data img dt) sp cur ∧
      Properties.Frames (Reloc.Args.data img dt) cur sp depth := by intro h;contradiction) :
    Reached i img t.model m sp cur ra limit mid := by
  obtain ⟨n,q,path,exit,answer⟩ := append pre pc ⟨rfl,rfl,small⟩ ro size signed cap args tree
    (fun permit => ⟨SkipProperty.argsDescriptor img dt,scratch permit⟩)
  obtain ⟨e,st,trace,_,mem⟩ := Reloc.Args.runTo i geom ok mapped path
  rw [exit] at trace
  have ptr := mem.lookup answer.out.ptr.known
  have count := mem.lookup answer.out.left.known
  rw [show cur+(0:PAddr) = cur from BitVec.add_zero cur,trunc8] at ptr
  rw [trunc8] at count
  exact ⟨n,q,e,st,path,answer,trace,by rw [Regs.eval_get,answer.out.stack];rfl,ptr,count⟩

end
end Function

end M0.Runtime.Reloc.Family.Queries.SkipEnter
