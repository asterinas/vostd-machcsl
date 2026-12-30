import M0.Runtime.Kspace.Pool.Miss.Search.Spec
import M0.Runtime.Kspace.Pool.Search.Proof

/-! The local miss reuses the BuddySet scan with eighteen buckets and
zero counts from order three onwards. There is no need to own code for
a successful match. -/
namespace M0.Runtime.Kspace.Pool.Miss.Search
open MachCSL M0.Early Allocation Metadata

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

def blocks (last : List Site) : Pool.Search.Code where
  first := beginSearch.take 7
  check := (beginSearch.drop 7).take 2
  setup := beginSearch.drop 9
  probe := probe.take 2
  advance := probe.drop 2
  accept := last

theorem linked (last : List Site) : Pool.Search.Linked KA.localAllocChunk 18 (blocks last) := by
  constructor <;> first | kernel_rfl | decide +kernel

private theorem addresses : ∀ j : Fin 18,
    let va := Pool.Search.countVA (KA.localPool + 8) j.val
    legal va 8 imageBank = true ∧ physical va = countPA j.val := by decide +kernel

theorem run {s : State} (h : Ready s) : ∃ t, Route sites entry s exitPC t ∧ Post s t := by
  have ready : Pool.Search.Ready imageBank (KA.localPool+8) (fun _ => 0) 3 18 s := by
    refine ⟨by decide,h.order,h.pool,?_⟩
    intro i lo hi
    obtain ⟨legal,eq⟩ := addresses ⟨i,hi⟩
    exact ⟨legal,by rw [eq]; exact h.empty i lo hi⟩
  have empty : Pool.Search.First (fun _ => 0) 3 18 18 :=
    ⟨by decide,Nat.le_refl _,fun _ _ _ => rfl,fun bad => False.elim (Nat.lt_irrefl _ bad)⟩
  obtain ⟨t,path,post⟩ := Pool.Search.run (linked []) (by intro _ bad; omega) ready empty
  exact ⟨t,path,post.mem,post.keeps _ (by decide),post.keeps _ (by decide),
    post.keeps _ (by decide),post.keeps _ (by decide),post.keeps⟩

end M0.Runtime.Kspace.Pool.Miss.Search
