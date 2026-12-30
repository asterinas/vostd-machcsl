import M0.Runtime.Kspace.Table.Loop.Supply

/-! A single copy of the instruction windows is sufficient for any
successful prefix. The index, child count and slot contents are updated
in lockstep, including the branch immediately after the final child. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}
variable {r : RegMap} {x : BitVec 32} {n : BitVec 16} {a : PAddr} {m m' : Memory} {len : Nat}

theorem addCount (n : BitVec 16) (k : Nat) :
    n + BitVec.ofNat 16 (k+1) = n + 1 + BitVec.ofNat 16 k := by
  rw [Nat.add_comm k 1,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem noWrap (small : n.toNat ≤ i) (hi : i < 512) : (n+1).toNat ≤ i+1 := by
  rw [BitVec.toNat_add]
  change (n.toNat + 1) % 2^16 ≤ _
  omega

variable [Board] {GF : BundledGFunctors} {α : Type} {w : Supply GF α}
    {a₀ a₁ a₂ : α} {xs : List PAddr}
    {hlc : HasLC} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {cpu : CPU}
variable [BootWindow] (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (calls : Calls w cpu cfg b rsw root d l)
include hc image p cov ram calls

/-- The same success epilogue runs after both a cache hit and a refill.
The caller has already installed the child pointer in the parent page. -/
theorem afterReturn {v : State} (start : Iteration b r s root d i x l n)
    (hi : i < 512) (reply : Filled w b s root child d n a₁ v) (f : Bytes) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Advance.entry
      (resources w cpu a₁ root f v) Advance.rows (cursor (i+1)) (resources w cpu a₁ root f t) ∧
      Supplied w b r root d (i+1) x l (n+1) a₁ t := by
  obtain ⟨t,back,out⟩ := Advance.run (rsw := rsw) cpu hc image p cov ram
    (start.returned p hi reply.1)
  have again := (start.restore p reply.1).advance p reply.1.child reply.1.distinct out
  exact ⟨t,(back.frame (block root 4096 f)).frame (w.assets a₁),
    again,calls.release reply.2 out.writes out.unlocked⟩

theorem one (take : w.take a₀ child a₁) (h : Supplied w b r root d i x l n a₀ s)
    (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i < 512) (zero : Enter.selected f i = 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
      (resources w cpu a₀ root f s) (rows w) (cursor (i+1))
      iprop(∃ t : State, ⌜Supplied w b r root d (i+1) x l (n+1) a₁ t⌝ ∗
        resources w cpu a₁ root (insert f i child) t) := by
  obtain ⟨u,body,entered⟩ := Enter.iterate cpu hc image (Tree.access cpu hc b rsw) ram
    h.1.live h.1.region h.1.slot.aligned hi f
  have start := h.1.enter p entered
  have invoke := calls.invoke take (r := r) (n := n) (x := x)
    ⟨start,calls.prepare h.2 entered.writes⟩ inner small zero entered.args
  rw [show cursor i = Enter.loopPC by rw [cursor,ite_eq_left hi]]
  refine (body.frame (w.assets a₀)).append ?_
  refine Binary.path.bind (post := Filled w b u root child d n a₁)
    (own := resources w cpu a₁ root (insert f i child)) invoke ?_
  intro v reply
  obtain ⟨t,back,out⟩ := afterReturn hc image p cov ram calls start hi reply (insert f i child)
  apply back.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem play (seq : Sequence w a₀ xs a₁) (h : Supplied w b r root d i x l n a₀ s)
    (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i + xs.length ≤ 512) (clear : Cleared f i) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
      (resources w cpu a₀ root f s) (rows w) (cursor (i + xs.length))
      iprop(∃ t : State,
        ⌜Supplied w b r root d (i + xs.length) x l (n + BitVec.ofNat 16 xs.length) a₁ t⌝ ∗
        resources w cpu a₁ root (fill f i xs) t) := by
  induction seq generalizing s f i n with
  | @nil a =>
    rw [List.length_nil,Nat.add_zero,show n + BitVec.ofNat 16 0 = n from BitVec.add_zero n,fill]
    have skip := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg (cursor i) (resources w cpu a root f s)
    have idle : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (cursor i)
        (resources w cpu a root f s) (rows w) (cursor i) (resources w cpu a root f s) :=
      Replay.Program.embedTransition skip (by simp)
    apply idle.consequence .rfl
    iintro H
    iexists s
    iframe H
    ipureintro
    exact h
  | @cons a a' z child xs take rest ih =>
    rw [List.length_cons] at hi ⊢
    have first := one hc image p cov ram calls take h inner small (by omega)
      (clear i (Nat.le_refl _) (by omega))
    rw [fill,show i + (xs.length+1) = i+1+xs.length by omega,addCount]
    refine Replay.Program.embedTransition (ys := rows w) (xs := rows w ++ rows w) ?_
      (fun _ hit => (List.mem_append.mp hit).elim id id)
    refine Binary.path.bind (post := Supplied w b r root d (i+1) x l (n+1) a')
      (own := resources w cpu a' root (insert f i child)) first ?_
    intro t out
    exact ih out (noWrap small (by omega)) (by omega) (clear.insertAt child)

end M0.Runtime.Kspace.Table.Loop
