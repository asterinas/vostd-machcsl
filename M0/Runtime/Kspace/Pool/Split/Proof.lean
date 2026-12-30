import M0.Runtime.Kspace.Pool.Divide.Spec
import M0.Runtime.Kspace.Pool.Detach.Global

/-! Instantiate the common split invariant for the global allocator table. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)

variable {b : BootConfig} {s t : State} {m : Memory} {a sp : PAddr} {req k : Nat} {model : Model}

theorem Data.atGlobal (h : Data b m a req k model) :
    Divide.Data b m a req k model Buddy.set 32 :=
  ⟨h.interior,h.owned,Detach.Buckets.ofGlobal h.stored,Detach.globalTable,
    by decide +kernel,h.pub,h.space,h.small,h.skipped,h.room⟩

theorem Ready.atGlobal (h : Ready b s a sp req k model) :
    Divide.Ready b s a sp req k model Buddy.set 32 :=
  ⟨h.toRegisters,h.toData.atGlobal,h.layout,h.smaller,h.set,h.offset,h.address⟩

theorem Post.atGlobal (h : Post b s t a sp req k model) :
    Divide.Post b s t a sp req k model Buddy.set 32 :=
  ⟨⟨⟨h.toRegisters,h.address,h.list,h.page,h.table,h.ref,h.counter,h.bound⟩,
    h.toData.atGlobal,h.layout,h.saved⟩,h.keeps,h.effect.toShape,h.effect.keep⟩

theorem Post.ofGlobal (h : Divide.Post b s t a sp req k model Buddy.set 32) :
    Post b s t a sp req k model :=
  ⟨⟨⟨h.toRegisters,h.address,h.list,h.page,h.method,h.ref,h.counter,h.limit⟩,
    ⟨h.interior,h.owned,h.stored.toGlobal,h.pub,h.space,h.small,h.skipped,h.room⟩,
    h.layout,h.saved⟩,h.keeps,h.effect.toShape,h.effect.keep⟩

end M0.Runtime.Kspace.Pool.Split
