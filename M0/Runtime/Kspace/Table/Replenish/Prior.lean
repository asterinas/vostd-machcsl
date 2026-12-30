import M0.Runtime.Kspace.Table.Replenish.Link
import M0.Runtime.Kspace.Cache.Refill.Spills
import M0.Runtime.Kspace.Refill.Capacity

/-! The count scan leaves the stack, saved caller and free lists intact.
A selected order can be used without requiring a separate allocation
witness in the boot theorem. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}

structure Prior (img : Image) (b : BootConfig) (s t : State) (root : PAddr) (d : Nat)
    (old : PAddr) (y : View) (r q : RegMap) : Prop where
  input : Input img b s root d old y
  post : Post img b s t root d old y
  ready : LocalReturn.Ready t q
  callee : Cache.Refill.Called r q d
  caller : Cache.Refill.Caller s r d
  saved : Cache.Refill.SavedAt s.regs r d t.mem
  gp : t.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace t.mem
  cpus : Word t.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)
  slots : ∀ i, Has t.mem (physical (Cache.pageVA KA.frameCache i)) 8
  deep : 432 ≤ d
  capacity : y.g.source.toNat + 32 ≤ 2^63 - 1
  dispatch : Finish.Dispatch t.mem

theorem prior (h : Input img b s root d old y) (post : Post img b s t root d old y)
    (deep : 432 ≤ d) (cap : y.g.source.toNat + 32 ≤ 2^63 - 1) (elf : Finish.ImageOK img) :
    ∃ r q, Prior img b s t root d old y r q := by
  obtain ⟨u,entered,result⟩ := post.trace
  obtain ⟨r,q,ready,call,caller,saved⟩ := entered.spills h.ready
  refine ⟨r,q,h,post,⟨(result.keeps 2 (by decide)).trans ready.sp,?_⟩,call,caller,?_,
    (result.keeps 3 (by decide)).trans entered.gp,?_,?_,?_,deep,cap,elf.dispatch post.held.ro⟩
  · rw [result.mem]; exact ready.saved
  · rw [result.mem]; exact saved
  · rw [result.mem]; exact entered.space
  · rw [result.mem]
    obtain ⟨_,reserve⟩ := h.reserve
    exact entered.keep h.ready reserve.cpus (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [result.mem]
  exact fun i => (entered.shape h.ready).has (h.pages.slots i)

theorem Prior.bound (h : Prior img b s t root d old y r₀ q) :
    y.l.source.toNat + (Select.selected y.l 3 - 3) ≤ 2^63 - 1 := by
  rw [← h.post.held.stored.shared]
  have small := (Select.first y.l (req := 3) (by decide)).upper
  have cap := h.capacity
  omega

end M0.Runtime.Kspace.Table.Replenish
