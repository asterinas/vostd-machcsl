import M0.Runtime.Reloc.Pattern.Reads

/-! Checking each load against every CPU field makes a batch of
observations expensive on large trees. Filter the mask for the current
node, the following node and the strings. Each whole-load check is unchanged.
No ordering, packing or disjointness of the holes is required. -/
namespace M0.Runtime.Reloc.Pattern.Sweep
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open Family

def focus (h : Mask) (lo len : Nat) : Mask :=
  {h with fields := h.fields.filter fun hole => !decide (hole.outside lo len)}

theorem focus_outside {h : Mask} {lo len i n : Nat}
    (bounds : lo ≤ i ∧ i+n ≤ lo+len) :
    (focus h lo len).outside i n ↔ h.outside i n := by
  constructor
  · rintro ⟨ram,test⟩
    refine ⟨ram,?_⟩
    intro hole mem
    by_cases out : hole.outside lo len
    · unfold Hole.outside at *
      omega
    exact test hole (List.mem_filter.mpr ⟨mem,by simp [out]⟩)
  rintro ⟨ram,test⟩
  exact ⟨ram,fun hole mem => test hole (List.mem_filter.mp mem).1⟩

private def select (h : Mask) (p : Params) (op : Load) : Value → Mask
  | .ptr a =>
    let i := a.toNat
    let base := p.delta .body
    let names := p.delta .names
    if base ≤ i ∧ i+op.width ≤ base+400 then focus h base 400
    else if base+400 ≤ i ∧ i+op.width ≤ base+400+400 then focus h (base+400) 400
    else if names ≤ i ∧ i+op.width ≤ names+438 then focus h names 438
    else h
  | _ => h

private theorem allowed (h : Mask) (p : Params) (op : Load) (a : Value) :
    Probe.allowed (select h p op a) op a = Probe.allowed h op a := by
  cases a with
  | ptr x =>
    simp only [select,Probe.allowed]
    split <;> rename_i bound
    · simp only [focus_outside bound]
    split <;> rename_i bnd
    · simp only [focus_outside bnd]
    split <;> rename_i strings
    · simp only [focus_outside strings]
    rfl
  | _ => rfl

variable [Stack.Window]

def observes (book : Footprint) (p : Params) (h : Mask) (d : Data) : Bool :=
  book.buckets.all fun bucket => bucket.all fun q =>
    Probe.valid p (select h p q.op (q.addr.eval p)) d q

theorem observes_eq (book : Footprint) (p : Params) (h : Mask) (d : Data) :
    observes book p h d = Probe.accepts book p h d := by
  simp only [observes,Probe.accepts,Probe.valid,allowed]
  rfl

end M0.Runtime.Reloc.Pattern.Sweep
