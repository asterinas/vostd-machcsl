import M0.Runtime.Kspace.Pool.Transfer.Caller.Recurse
import M0.Runtime.Kspace.Pool.Transfer.Caller.Loop

/-! The two recursive calls consume consecutive allocator states.
The second starts at the retry site and returns to the same caller.
This induction is independent of a concrete free-list model. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {α : Type} {w : Model α} {x y : α} {k : Nat}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF}

theorem proof (m : Machine p w) (eval : Eval w x k y) : Runs p w x k y := by
  induction eval with
  | empty miss lo =>
    intro d r s again h room small
    obtain ⟨u,call,back,edit⟩ := allocate m h room small miss
    obtain ⟨t,exit,done⟩ := emptyPath m back lo
    exact ⟨t,call.trans exit,done.before edit⟩
  | pair miss more _ _ one two =>
    intro d r s again h room small
    obtain ⟨u,call,back,edit⟩ := allocate m h room small miss
    obtain ⟨t,exit,done⟩ := pairPath m back room small more one two
    exact ⟨t,call.trans exit,done.before edit⟩
  | small hit fits send =>
    intro d r s again h room small
    obtain ⟨u,call,back,edit⟩ := allocate m h room small hit
    obtain ⟨t,exit,done⟩ := smallPath m back room fits send
    exact ⟨t,call.trans exit,done.before edit⟩
  | large hit big aligned send =>
    intro d r s again h room small
    obtain ⟨u,call,back,edit⟩ := allocate m h room small hit
    obtain ⟨t,exit,done⟩ := largePath m back room small big aligned send
    exact ⟨t,call.trans exit,done.before edit⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
