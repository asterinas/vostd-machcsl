import M0.Memory.Reuse

/-! Propose a cover of the new instruction fetches using halfwords,
the minimum RVC instruction width. Each halfword must either belong
to an earlier four-byte fetch or be available in the current RAM pool.
The kernel rechecks both sets and coverage of every byte. -/

namespace M0
open MachCSL M0.Mapped

namespace FetchCover

abbrev Pairs := List (PAddr × PAddr)

/-- Executed only while elaborating a concrete image. Gaps may be
included in an interval only if the entire interval is available. -/
def propose (r : FreeRAM) (old more : Switch.Code) : Pairs × Slots := Id.run do
  let mut known : Std.HashMap PAddr PAddr := {}
  for pc in pcs old do
    known := (known.insert pc pc).insert (pc + 2) pc
  let mut reuse : Pairs := []
  let mut fresh : Slots := []
  let mut last : Option PAddr := none
  let chunks := (pcs more).flatMap fun pc => [pc, pc + 2]
  for a in chunks.mergeSort (fun x y => x.toNat ≤ y.toNat) do
    if last == some a then continue
    last := some a
    if let some pc := known[a]? then
      reuse := (pc, a) :: reuse
      continue
    if let (base, len) :: rest := fresh then
      let size := a.toNat + 2 - base.toNat
      if size ≤ len + 2 || r.allows base size then
        fresh := (base, size) :: rest
        continue
    fresh := (a, 2) :: fresh
  return (reuse.reverse, fresh.reverse)

def overlapBytes (pairs : Pairs) :=
  pairs.flatMap fun p => BootImage.window p.2 2

theorem overlap_known [Board] (old : Switch.Code) (pairs : Pairs)
    (h : pairs.all (fun p => (Mapped.pcs old).contains p.1 && decide (inRam p.1 4) &&
      decide (inRam p.2 2) && p.1.toNat ≤ p.2.toNat && p.2.toNat + 2 ≤ p.1.toNat + 4) = true) :
    SharedCode old (overlapBytes pairs) := by
  intro a ha
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp ha
  have hv := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hv
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  have := (BootImage.mem_window h3).mp hm
  exact ⟨p.1, h1, h2, (BootImage.mem_window h2).mpr ⟨by omega, by omega⟩⟩

theorem checked [Board] (r : FreeRAM) (old more : Switch.Code) (plan : Pairs × Slots)
    (prev : plan.1.all (fun p => (Mapped.pcs old).contains p.1 && decide (inRam p.1 4) &&
      decide (inRam p.2 2) && p.1.toNat ≤ p.2.toNat && p.2.toNat + 2 ≤ p.1.toNat + 4) = true)
    (avail : plan.2.all (fun q => r.allows q.1 q.2) = true)
    (cover : (unread more (overlapBytes plan.1)).all (fun a => plan.2.any (fun q =>
      q.1.toNat ≤ a.toNat && a.toNat < q.1.toNat + q.2)) = true) :
    ∃ shared, SharedCode old shared ∧ ∀ a ∈ unread more shared, r.free a.toNat :=
  ⟨_, overlap_known old plan.1 prev, r.freshBytes plan.2 _ _ avail cover⟩

macro "fetch_coverage% " ram:term:max old:term:max more:term:max : term =>
  `(M0.FetchCover.checked $ram $old $more
    (by_elab return Lean.toExpr (M0.FetchCover.propose $ram $old $more))
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end FetchCover
end M0
