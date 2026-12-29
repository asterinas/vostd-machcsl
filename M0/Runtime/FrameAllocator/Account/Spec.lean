import M0.Runtime.Format.Log.Link
import M0.Runtime.FrameAllocator.Chunk.Insert
import M0.Runtime.FrameAllocator.Release.Preserve

/-! The caller keeps the iterator state across the whole serial operation.
The byte counter is updated only after unlocking the port and resolving
the allocator method in the image. -/
namespace M0.Runtime.FrameAllocator.Account
open MachCSL LeanRV64D M0.Early M0.Mapped Format Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

structure ImageOK (img : Image) : Prop where
  text : Console.Log.Literals img .allocator
  dots : Console.Dots img
  method : Feed.ImageOK img
  buddy : Buddy.ImageOK img

structure Post (img : Image) (q s t : State) (lo hi : PAddr) (fresh : Bool := true) : Prop where
  trace : ∃ r u v w x y z, Feed.Globals img q.mem fresh ∧ Feed.Log.Post q r lo hi ∧
    WriteLog.Post r s lo hi ∧ Console.Log.Back s u ∧ Release.Post r u v ∧
    Feed.Post v w lo hi (Feed.dataPtr img) ∧ Add.Post w x lo (hi - lo) ∧ Split.Post x y lo (hi - lo) ∧
    Choose.Post y z true lo (hi - lo) ∧ Chunk.Invoked z t true lo (hi-lo)

end M0.Runtime.FrameAllocator.Account
