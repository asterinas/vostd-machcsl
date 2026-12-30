import M0.Certificates.Family.Queries.SkipProperty.Spec

/-! A sequence of property records in the structure block.
When properties are disabled the empty sequence requires no descriptor,
string table, or extra stack allocation. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

inductive Items (dt : File) (mask : Mask) (limit : Nat) (enabled : Bool) : Nat → Nat → Prop where
  | done {j : Nat} : Items dt mask limit enabled j j
  | more {j mid stop : Nat} {key : Fdt.Name} (useProps : enabled = true)
      (record : SkipProperty.Record dt mask limit j mid key)
      (tail : Items dt mask limit enabled mid stop) :
      Items dt mask limit enabled j stop

omit [Stack.Window] in
theorem Items.bound (items : Items dt mask limit enabled j stop) : j ≤ stop := by
  induction items with
  | done => exact Nat.le_refl _
  | more _ item _ ih =>
    have := item.endAt
    omega

/-- The parser contract is required only when nonempty lists are admitted.
It will be discharged once per active stack frame from the stream descriptor
and the writable areas of parse and str_at_offset. -/
def Parser (d : Data) (dt : File) (mask : Mask) (sp cur : PAddr)
    (caller : Value) (limit : Nat) (enabled : Bool) : Prop :=
  enabled = true → ∀ {j mid : Nat} {key : Fdt.Name},
    SkipProperty.Record dt mask limit j mid key → Parse mask d sp cur caller limit j mid

theorem Protected.trans {xs ys zs : Cells} (h : Protected xs ys sp cur)
    (g : Protected ys zs sp cur) : Protected xs zs sp cur :=
  fun a v hi clear slot => g a v hi clear (h a v hi clear slot)

theorem Protected.saved {xs ys : Cells} {c : SkipReturn.Caller} (h : Protected xs ys sp cur)
    (ord : Order sp) (ok : SkipReturn.Layout sp cur) (slots : SkipReturn.Saved xs sp c) :
    SkipReturn.Saved ys sp c := by
  obtain ⟨a,b,c,e⟩ := ord
  exact ⟨h _ _ (by omega) ok.ra slots.ra,h _ _ (by omega) ok.s0 slots.s0,
    h _ _ (by omega) ok.s1 slots.s1,h _ _ (by omega) ok.s2 slots.s2,
    h _ _ (by omega) ok.s3 slots.s3⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
