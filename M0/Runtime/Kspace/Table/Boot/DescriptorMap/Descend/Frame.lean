import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Spec

/-! While searching a vacant slot the machine overwrites a 24-byte
entry below the saved registers. Publishing a guard changes one pair
in the guard array and the live level, leaving the lock level intact. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent root : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory} {job : Aim} {extra : Nat}

abbrev Region (q : PAddr) (k : Nat) :=
  (physical entrySP).toNat + 24 ≤ q.toNat ∧
  q.toNat + k ≤ initStackPA.toNat + initStackSize

abbrev Outside (q : PAddr) (k : Nat) :=
  Region q k ∧
  (q.toNat + k ≤ (physical origin).toNat ∨ (physical origin).toNat + 32 ≤ q.toNat) ∧
  (q.toNat + k ≤ (physical (origin+104)).toNat ∨ (physical (origin+104)).toNat + 1 ≤ q.toNat)

def Keep (m n : Memory) :=
  ∀ {q k val}, Word m q k val → Region q k → Word n q k val

theorem Stable.transfer (h : Stable b t m job)
    (copy : ∀ {q k val}, Word m q k val → Outside q k → Word n q k val) :
    Stable b t n job := by
  have read {q k val} (w : Read imageBank m q k val) (area : Outside (physical q) k) :
      Read imageBank n q k val := ⟨w.1,copy w.2 area⟩
  refine ⟨?_,⟨read h.request.present (by decide +kernel),
    read h.request.level (by decide +kernel),read h.request.flags (by decide +kernel),
    read h.request.kind (by decide +kernel),read h.request.address (by decide +kernel)⟩,
    read h.current (by decide +kernel),read h.start (by decide +kernel),
    ⟨read h.range.token (by decide +kernel),read h.range.location (by decide +kernel),
      read h.range.position (by decide +kernel),read h.range.stop (by decide +kernel)⟩⟩
  intro c hit
  have ok : ∀ i ∈ DirectMap.Enter.slots,
      Outside (physical (entrySP + i.2.signExtend 64)) 8 := by decide +kernel
  exact read (h.saved c hit) (ok c hit)

theorem Gap.copy (h : Gap m step) (copy : Keep m n) : Gap n step := by
  obtain ⟨old,payload⟩ := h.stale
  exact ⟨⟨h.empty.1,copy h.empty.2 (by cases step <;> decide +kernel)⟩,
    old,payload.1,copy payload.2 (by cases step <;> decide +kernel)⟩

abbrev tracked : List (BitVec 5) := [3,8,9,20,21,22,23,24]

theorem Registers.copy (h : Registers job s)
    (same : ∀ k ∈ tracked, u.regs.get k = s.regs.get k) : Registers job u :=
  ⟨(same 3 (by decide)).trans h.gp,
    ⟨(same 8 (by decide)).trans h.test.cursor,(same 21 (by decide)).trans h.test.level,
      (same 20 (by decide)).trans h.test.factor,(same 22 (by decide)).trans h.test.bias⟩,
    (same 9 (by decide)).trans h.arg,(same 23 (by decide)).trans h.max,
    (same 24 (by decide)).trans h.active⟩

theorem copyView (h : View b m root) (keep : Keep m n) : View b n root := by
  have read {q k val} (w : Read imageBank m q k val) (area : Region (physical q) k) :
      Read imageBank n q k val := ⟨w.1,keep w.2 area⟩
  apply updateView h _ _ (read h.beginAt (by decide +kernel)) (read h.stop (by decide +kernel))
    (read h.current (by decide +kernel))
  · intro i hi v old
    exact ⟨v,read old (by rcases slotCases hi with rfl|rfl|rfl|rfl <;> decide +kernel),fun _ => rfl⟩
  · exact read h.descriptor (by
      have bound := (guard b).bound
      generalize (guard b).index = j at *
      rcases slotCases bound with rfl|rfl|rfl|rfl <;> decide +kernel)

theorem Pending.copy (h : Pending b t s root step job) (keep : Keep s.mem u.mem)
    (held : Cursor.Lock.HeldAt b u.mem root (livePage b).level)
    (same : ∀ k ∈ tracked, u.regs.get k = s.regs.get k) : Pending b t u root step job :=
  ⟨h.regs.copy same,h.stable.transfer (fun old ok => keep old ok.1),
    ⟨h.level.1,keep h.level.2 (by decide +kernel)⟩,
    h.gap.copy keep,fun top => (h.lower top).copy keep,
    ⟨⟨held,h.anchor.original.mapped⟩,copyView h.anchor.view keep⟩,h.below⟩

theorem Source.call (h : Source img b t s root a child word g inv step job extra) (p : Plan b)
    (found : Walk.Found b s v child (depth step) job.va) :
    Call img b t v root a child word inv step job extra := by
  have supply := h.supply.stack p found.writes (by decide +kernel)
  have pending : Pending b t v root step job := by
    apply h.pending.copy (fun old ok => found.writes.keep old (.inl ok.1))
    · exact h.pending.anchor.original.held.keep p found.writes (by decide +kernel)
    intro k hit
    obtain ⟨_,visit,out,_⟩ := found.trace
    have safe : ∀ k ∈ tracked, k ∉ [1,10,11,12,13,14] ∧ k ∉ [10,12,13,14,15] := by decide +kernel
    exact (out.keeps k (safe k hit).1).trans (visit.keeps k (safe k hit).2)
  obtain ⟨_,_,vacant,call⟩ := found.trace
  exact ⟨.ofVacancy vacant call supply h.level pending.regs.gp (slotBound _ _),pending,h.supply.enough,h.away⟩

theorem Call.separate (h : Call img b t v root a child word inv step job extra) :
    Attach.fresh inv ≠ root ∧ root ∉ (Attach.spent inv).pending.reverse := by
  have miss := h.away
  rw [(Attach.split h.ready.enough).1,List.reverse_cons,List.mem_append,List.mem_singleton] at miss
  exact ⟨fun eq => miss (.inr eq.symm),fun hit => miss (.inl hit)⟩

theorem Call.returned (h : Call img b t v root a child word inv step job extra)
    (out : Attach.Attached img b v z a child word (depth step) inv job.count) :
    Pending b t z root step job := by
  apply h.pending.copy (fun old ok => out.keep old ok.1 ok.2)
  · exact out.locks h.separate.1 h.pending.anchor.original.held
  intro k hit
  have safe : ∀ k ∈ tracked, k ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  exact out.restored k (safe k hit)

theorem Call.resume (h : Call img b t v root a child word inv step job extra)
    (out : Attach.Attached img b v z a child word (depth step) inv job.count) :
    Resume.Ready z origin (Slot.va (Attach.fresh inv) 0) job.page.tag step := by
  have kept := h.returned out
  exact ⟨kept.regs.test.cursor,out.tag,out.value,kept.regs.test.level,kept.regs.max,
    kept.regs.active,kept.level,kept.gap.empty,kept.gap.stale⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
