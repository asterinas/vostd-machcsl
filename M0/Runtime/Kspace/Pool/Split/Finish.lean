import M0.Runtime.Kspace.Pool.Split.Spec
import M0.Runtime.Kspace.Pool.Finish.Spec

/-! The debit and final drop see the residual left half and the
total prior to the request. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)

variable {b : BootConfig} {s t : State} {a sp : PAddr} {req k : Nat} {model : Model}

theorem amount (a : PAddr) (req k : Nat) (model : Model) :
    (distribute a req k model).amount = model.amount := by
  induction k generalizing model with
  | zero => rfl
  | succ i ih =>
    rw [distribute]
    split
    · exact ih _
    rfl

theorem Post.finish (post : Post b s t a sp req k model)
    (layout : Finish.Drop.Layout sp) (dispatch : Finish.Dispatch t.mem) :
    Finish.Ready b t true req a sp (distribute a req k model).amount :=
  ⟨post.small,post.spAt,post.requested,post.cursor,
    ⟨post.address,post.layout.save,post.saved⟩,post.interior.frame,post.stored.amount,
    post.owned.ref,post.owned.vtable,post.space,layout,dispatch⟩

end M0.Runtime.Kspace.Pool.Split
