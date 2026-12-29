import M0.Runtime.Metadata.Borrow.Captured.Protect
import M0.Runtime.Metadata.Borrow.Publish.Available
import M0.Runtime.Format.Resume

/-! Link the ISA once cell published during boot to the two subsequent
reads in the leaf encoder. The upper mask is data from the running
kernel. No particular choice of its A/D flag is assumed. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL LeanRV64D M0.Early Allocation
open Node (frame)
open Report (Word)
open Format.Console
open private offStack from M0.Runtime.Format.Resume

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure Extensions (m : Memory) : Prop where
  ready : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  mask : Has m (KA.highPA KA.isaExtensions + 8) 8

namespace Extensions

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}

theorem atResume (post : EarlyBootPost b r xs m)
    (released : Unlock.Post b ys m q rest) : Extensions (frame q ys rest).mem := by
  have cell : Word (Node.Cpus.memory xs m) (KA.highPA KA.isaExtensions + 16) 4 2 :=
    post.report.published.2.2.2.2.2.2.1
  refine ⟨released.writes.keep (offStack cell) (by decide +kernel),?_⟩
  have space := post.space.transport (t := (frame q ys rest).mem) released.shape
  first
  | exact hasInside space.bss (by unfold View.Interval.inside; decide +kernel)
  | exact hasInside space.after (by unfold View.Interval.inside; decide +kernel)

theorem afterPublish {s u v w y x t origin : State} {n : BitVec 32}
    (h : Extensions origin.mem) (p : Plan b) (gp : bootGP origin.regs)
    (post : Descriptor.Done b origin xs s) (called : Borrow.Post s u)
    (updated : Guard.Post n u v) (locked : Acquire.Post v w)
    (root : Root.Post w y) (walk : Writeback.Post y x) (published : Publish.Post x t KA.rootPageTable) :
    Extensions t.mem := by
  have base : bootGP u.regs := by
    unfold bootGP
    rw [called.regs]
    exact post.gp.trans gp
  have keep := preserved base updated locked root walk published
  have flag := called.offFrame post.stack (Borrow.preserved p post h.ready)
  exact ⟨keep.keep flag (by decide +kernel),keep.has (called.shape.has (post.available h.mask))⟩

theorem keep {a : PAddr} {k : Nat} (h : Extensions m) (w : Writes m rest a k)
    (sep : apart a k (KA.highPA KA.isaExtensions + 16) 4 := by decide +kernel) :
    Extensions rest := ⟨w.keep h.ready sep,w.has h.mask⟩

end Extensions
end M0.Runtime.Metadata.Borrow.Captured
