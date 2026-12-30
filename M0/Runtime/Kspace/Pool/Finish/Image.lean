import M0.Runtime.Kspace.Pool.Finish.Code
import M0.Runtime.FrameAllocator.Enlist.Code
import M0.Runtime.Format.Rules

/-! The free-head vtable selects the actual on_drop routine while
the optional destructor entry is null. Each read must also be backed
by ownership of the live read-only data when the call executes. -/
namespace M0.Runtime.Kspace.Pool.Finish
open MachCSL FrameAllocator
open Format (Literal)

structure ImageOK (img : Image) : Prop where
  destructor : Literal img Enlist.table 8 0
  callback : Literal img (Enlist.table + 32) 8 KA.onDrop

end M0.Runtime.Kspace.Pool.Finish
