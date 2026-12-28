import M0.DeviceTree.DeviceTree

/-! Relate the enabled count to the file size without imposing any
particular CPU layout or status encoding. Every recorded child costs
at least two tokens. A node on the open stack already paid for one. -/
namespace M0.Runtime
open MachCSL

namespace Fdt

set_option maxHeartbeats 1200000

private theorem close_children {t u : PartialTree} {node : Node} {stack : List Node}
    (ok : close t node stack = some u) :
    u.children.length ≤ t.children.length + 1 := by
  unfold close at ok
  split at ok
  · obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    simp
  · split at ok
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
      cases e
      simp
    split at ok
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
      cases e
      simp
    cases ok
    simp
  · split at ok <;> cases ok <;> simp
  · cases ok
    simp

private theorem walk_children {dt : File} {h : Header} {pos fuel : Nat}
    {stack : List Node} {t : PartialTree} {tr : Tree}
    (ok : walk dt h pos stack t fuel = some tr) :
    2 * tr.children.length ≤ 2 * t.children.length + stack.length + fuel := by
  induction fuel generalizing pos stack t with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk.eq_def] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
      have bound := ih go
      rw [List.length_cons] at bound
      omega
    · cases stack with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨_,step,go⟩ := Option.bind_eq_some_iff.mp ok
        have h₁ := close_children step
        have h₂ := ih go
        rw [List.length_cons]
        omega
    · cases stack with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
        obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
        obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
        have bound := ih go
        rw [List.length_cons] at bound ⊢
        omega
    · exact Nat.le_succ_of_le (ih ok)
    · obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
      cases go
      simp only [List.length_reverse]
      omega
    · contradiction

theorem parse_children {dt : File} {tr : Tree} (ok : parse dt = some tr) :
    40 + 8 * tr.children.length ≤ dt.size := by
  obtain ⟨h,hd,run⟩ := Option.bind_eq_some_iff.mp ok
  have bound := walk_children run
  change 2 * tr.children.length ≤ 2 * 0 + 0 + (h.stop - h.start) / 4 at bound
  unfold header at hd
  obtain ⟨_,_,hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_,_,hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_,limits,e⟩ := Option.bind_eq_some_iff.mp hd
  cases e
  simp [guard] at limits
  dsimp only at bound
  omega

end Fdt

theorem discover_bytes {dt : File} {r : Resources} (ok : discover dt = some r) :
    40 + 8 * r.ids.length ≤ dt.size := by
  obtain ⟨t,parsed,decoded⟩ := Option.bind_eq_some_iff.mp ok
  have bound := Fdt.parse_children parsed
  have le := List.length_filterMap_le (f := Fdt.hartId dt) (l := t.children)
  unfold Fdt.resources at decoded
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  cases go
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) bound

namespace Fdt

theorem be_lt (dt : File) (off n : Nat) : be dt off n < 256^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have byte : dt.byte (off+n) < 256 := by
      unfold Binary.File.byte
      split
      · exact Nat.mod_lt _ (by decide)
      · decide
    rw [be,Nat.pow_succ]
    omega

private theorem hartId_lt {dt : File} {id : Nat} {node : Node} (ok : hartId dt node = some id) :
    id < 2^32 := by
  unfold hartId at ok
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp ok
  have read : cell dt node "reg" = some id := by
    split at go <;> repeat' first | exact go | obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨prop,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp read
  cases e
  exact be_lt dt prop.off 4

end Fdt

/-- RAM uses two cells per field and each enabled ID uses one. -/
theorem discover_limits {dt : File} {r : Resources} (ok : discover dt = some r) :
    r.ram.base < 2^64 ∧ r.ram.size < 2^64 ∧ ∀ id ∈ r.ids, id < 2^32 := by
  obtain ⟨t,_,decoded⟩ := Option.bind_eq_some_iff.mp ok
  unfold Fdt.resources at decoded
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨p,_,go⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
  cases go
  refine ⟨Fdt.be_lt dt p.off 8,Fdt.be_lt dt (p.off+8) 8,?_⟩
  intro id mem
  obtain ⟨_,_,read⟩ := List.mem_filterMap.mp mem
  exact Fdt.hartId_lt read

end M0.Runtime
