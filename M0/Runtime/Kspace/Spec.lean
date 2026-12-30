import M0.Runtime.Kspace.FromAllocator
import M0.Runtime.Kspace.Record.Preserve
import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Kspace.Pool.Spec
import M0.Runtime.Kspace.Pool.Finish.Image
import M0.Runtime.Kspace.Cache.Seed
import M0.Runtime.Format.Inline.Spec
import M0.Runtime.FrameAllocator.Account.Spec

/-! A successful transition starts with the completed free lists. The
logger returns its lock before the kernel asks for its first table page.
The empty local cache is held during the batch refill request. -/
namespace M0.Runtime.Kspace
open MachCSL M0.Early M0.Mapped FrameAllocator Format

structure ImageOK (img : Image) : Prop where
  account : Account.ImageOK img
  text : Console.Inline.Text img
  table : Next.ImageOK img
  initial : Cache.imageOK img = true
  drop : Pool.Finish.ImageOK img

structure Post (img : Image) (s t : State) : Prop where
  initial : Drain.Returned img s
  trace : ∃ u v w, Record.Done s u ∧ Next.Post u v ∧ Cache.Enter.Ready v ∧
    Cache.Enter.Post v w ∧ Pool.Post w t

end M0.Runtime.Kspace
