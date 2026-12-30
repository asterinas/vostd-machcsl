import M0.Runtime.Kspace.Pool.Transfer.Eval.Drain
import M0.Runtime.Kspace.Pool.Transfer.Eval.Proof

/-! Instantiate the transfer bound at boot. The original partition
supplies the ID and buddy facts. The initial request may have failed
or consumed a block after splitting it any number of times. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

open M0.Runtime.Pools M0.Regions.Normalize
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {before mem : Memory}

theorem Initial.ofLists (stored : Lists.Stored b mem g) (sep : Separated g) : Initial g :=
  ⟨fun _ _ hi member => stored.aligned hi member,sep,by have := stored.issued.source; omega⟩

theorem Initial.ofCurrent (stored : Lists.Stored b before g) (sep : Separated g)
    (small : k < 32) (buckets : Stock.Buckets b mem (Serve.current g k)) :
    Initial (Serve.current g k) := by
  refine ⟨?_,sep.current stored small,?_⟩
  · intro i a hi member
    obtain ⟨_,_,node⟩ := (buckets.bucket i hi).chain.get member
    exact node.aligned
  have bound := stored.issued.source
  have limit := (selected_spec g small).upper
  have step := current_source g k (by omega)
  omega

theorem Initial.boot (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
    (stored : Lists.Stored b before (Drain.finalModel b c)) (small : k < 32)
    (buckets : Stock.Buckets b mem (Serve.current (Drain.finalModel b c) k)) :
    Initial (Serve.current (Drain.finalModel b c) k) :=
  ofCurrent stored (Separated.finalModel p supply cov) small buckets

end M0.Runtime.Kspace.Pool.Transfer.Pools
