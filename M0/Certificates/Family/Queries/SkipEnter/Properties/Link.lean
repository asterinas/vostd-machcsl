import M0.Certificates.Family.Queries.SkipEnter.Properties.Frames
import M0.Certificates.Family.Queries.SkipProperty.Link
import M0.Certificates.Family.Queries.SkipEnter.Function.Proof

/-! Discharge the parser contract on every active frame. Only the
read-only DTB descriptor and the available stack space remain as inputs
to the function proof. No intermediate machine states are supplied. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipProperty (Descriptor)

theorem Storage.parser (storage : Storage d sp cur)
    (src : Source d dt) (ro : SkipReturn.MaskLiteral d) (desc : Descriptor d dt)
    (arg : caller = .lit KA.deviceTree) :
    Parser d dt mask sp cur caller limit true := by
  intro _ j mid key item
  have valid : SkipProperty.Valid d dt mask sp cur caller limit j mid :=
    ⟨src,ro,desc,storage.area,storage.buffer,arg,⟨key,item⟩⟩
  intro s input pos
  exact valid.parse input pos

theorem Frames.levels (frames : Frames d cur sp depth)
    (src : Source d dt) (ro : SkipReturn.MaskLiteral d) (desc : Descriptor d dt)
    (arg : caller = .lit KA.deviceTree) :
    Levels d dt mask cur caller limit true sp depth := by
  induction depth generalizing sp with
  | zero => trivial
  | succ depth ih =>
    rw [Frames] at frames
    exact ⟨frames.1.parser src ro desc arg,ih frames.2⟩

/-- Complete skip_current_node on a node with properties at any depth.
The root's calling convention is the same as for its recursive children. -/
theorem run {ra : PAddr} {key : Fdt.Name}
    (src : Source d dt) (ro : SkipReturn.MaskLiteral d) (desc : Descriptor d dt)
    (size : limit ≤ dt.size) (signed : limit < 2^63) (cap : Function.Capacity d sp cur depth)
    (args : Function.Input s sp cur ra j limit) (arg : s.regs.get 11 = .lit KA.deviceTree)
    (tree : Function.Tree dt mask limit j stop depth key true)
    (storage : Storage d sp cur) (frames : Frames d cur sp depth) :
    ∃ n t, Family.run mask d KA.skipNode s n = some (jumpPc ra,t) ∧
      Function.Result s t sp cur ra limit stop :=
  Function.execute src ro size signed cap args tree (storage.parser src ro desc arg)
    (frames.levels src ro desc arg)

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
