import M0.Runtime.Geometry.Search.Proof
import M0.Runtime.Geometry.Search.TagFirst
import M0.Runtime.Geometry.Search.BoundFirst

/-! Pure row selection determines both the interval and the sequence of
decoded instructions to execute. No branch certificate is needed. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def discover (rs : List Region) (x : Nat) : Interval :=
  let tag := tagResult (word x) rs
  ⟨x,(boundResult (word x) rs).toNat,wide tag,
    tagCode (word x) rs ++ boundCode (word x) tag rs⟩

theorem discover_valid {dst : Bytes} {rs : List Region} (rows : Rows dst 0 rs)
    (cap : rs.length ≤ 512) {x : Nat} (has : rs.any (future (word x)) = true) :
    (discover rs x).valid rs.length dst := by
  intro xs n high s hs
  let q : Context := ⟨rs.length,xs,dst,n,word x,high⟩
  have pos : 0 < rs.length := by
    cases rs with
    | nil => contradiction
    | cons => simp
  obtain ⟨u,run,st⟩ := tagSearch q rs rows rfl pos cap hs
  refine chain run ?_
  obtain ⟨t,bt,ok⟩ := boundSearch q _ rs rows rfl cap has st
  refine ⟨t,bt,?_⟩
  have eq (a : Addr) : word a.toNat = a := by simp [word]
  dsimp only [discover]
  rw [eq]
  exact ok

end Search
end M0.Runtime.Geometry.Normalize
