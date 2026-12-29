import M0.Runtime.Metadata.Mark.Table
import M0.Runtime.Format.Resume
import M0.Runtime.Metadata.Borrow.Preserve

/-! The formatter and serial release preserve the published table.
The descriptor allocation and stores all lie outside its byte range. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation M0.Regions.Normalize
open Node (frame)
open M0.Rust.PostFdt (earlyPA)
open private M0.Runtime.Format.Console.offStack from M0.Runtime.Format.Resume

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

variable {b : BootConfig} {r q : RegMap} {xs ys data : Bytes} {m rest : Memory}
    {rs : List Region} {s t : State} {n : Nat}

theorem Table.atResume (post : EarlyBootPost b r xs m)
    (released : Format.Console.Unlock.Post b ys m q rest) :
    Table (layoutFor b).regions (frame q ys rest).mem := by
  apply Table.keep (m := Node.Cpus.memory ys m) _ released.writes
  apply (Table.fromReport post.report post.space).transport
  intro a k _ word hit
  refine M0.Runtime.Format.Console.offStack word ?_
  intro covers
  have endAt : initStackPA.toNat + initStackSize < Report.info.toNat := by decide +kernel
  have := Nat.lt_of_lt_of_le endAt hit.1
  have bound := (View.inside_iff.mpr covers).2
  change a.toNat + k ≤ initStackPA.toNat + initStackSize at bound
  omega

theorem Table.descriptors (h : Table rs s.mem) (p : Plan b)
    (done : Descriptor.Through b s data t n) : Table rs t.mem := by
  apply h.transport
  intro a k _ word hit
  refine Borrow.preserved p done word ?_
  have top : earlyPA.toNat + 1 < Input.Tail.apPA.toNat := by decide +kernel
  have endAt := Nat.lt_of_le_of_lt hit.2 top
  have start := hit.1
  refine ⟨⟨Nat.le_of_lt endAt,by omega⟩,?_,?_,?_,?_,?_⟩
  all_goals exact .inl (Nat.le_trans (by decide +kernel) start)

end M0.Runtime.Metadata.Mark
