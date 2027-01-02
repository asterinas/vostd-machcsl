import M0.Certificates.Family.Queries.SkipFeature.Usable.Plan

/-! Relate the recovered slice to the token stream. Compose the
property, string and comparison contracts and retain the ABI after
the caller's symbolic registers have been substituted. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)
open Fdt.Format (Token Head)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {img : Image} {dt : File} {hdr : Fdt.Header} {j n : Nat}
  {xs ts : List Token} {c t : Cut} {node : Fdt.Node} {a : Call}

theorem fields_correct (ok : fields dt hdr n j = some xs)
    (stream : Fdt.Format.TokenStream dt hdr j ts) :
    Fdt.Format.Library.properties xs = Fdt.Format.Library.properties ts := by
  induction n generalizing j ts xs with
  | zero => cases ok
  | succ n ih =>
    rw [fields] at ok
    cases stream with
    | last h => rw [h] at ok; contradiction
    | step h tail =>
      rename_i k sym rest
      rw [h] at ok
      obtain ⟨_,eq,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      cases sym with
      | enter | leave => cases ok; rfl
      | nop => exact ih (ts:=rest) ok tail
      | property key value =>
        obtain ⟨_,read,eq⟩ := Option.bind_eq_some_iff.mp ok
        cases eq
        simp only [Fdt.Format.Library.properties,ih read tail]

/-- Whenever the source token stream is available, the local projection
is exactly the library's node. No sibling or suffix is assumed empty. -/
theorem Call.node_eq {key : Fdt.Name} (header : Fdt.header dt = some hdr)
    (stream : Fdt.Format.TokenStream dt hdr (a.name-4) (⟨a.name-4,.enter key⟩ :: ts))
    (read : a.node dt = some node) : node = Fdt.Format.Library.enter key ts := by
  cases stream with
  | step token body =>
    unfold Call.node at read
    rw [header] at read
    obtain ⟨_,eq,read⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    rw [token] at read
    simp only [guard] at read
    split at read <;> try contradiction
    rename_i check
    rw [check.2.2] at body
    obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨xs,ok,read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    simp only [Fdt.Format.Library.enter,fields_correct ok body]

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value from M0.Certificates.Family.Queries.SkipFeature.Registers

theorem Call.post_actual {r : Regs} (entry : a.entry dt c)
    (post : a.post dt node c t) (gp : r.get 3 = .reg 3) :
    a.post dt node c (Substitution.cut r t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ground⟩ := entry
  obtain ⟨pc,result,keep,held⟩ := post
  refine ⟨pc,?_,?_,?_⟩
  · rw [Substitution.cut,Cut.thaw]
    change (Substitution.regs r t.model.regs).get 10 = _
    rw [Substitution.get,result]
    rfl
  · rw [Substitution.cut,Cut.thaw]
    change (Substitution.regs r t.model.regs).get 3 = _
    rw [Substitution.get,keep]
    exact gp
  intro i stable
  rw [Substitution.cut,Cut.thaw]
  change Substitution.value r (t.model.regs i) = _
  rw [held i stable]
  exact M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value (ground i stable) r

theorem Call.run (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (entry : a.entry dt c) (out : a.post dt node c t)
    (checked : batch img dt c (profile dt node).ops = some t) :
    ∃ n, Segment img dt c t n ∧ ∀ {other}, Agreement (probeMask dt) dt other →
      ∃ u, Feature.Path (Feature.data img other) c u n ∧ a.post dt node c u := by
  obtain ⟨n,path⟩ := sequence_sound (step:=Op.next img dt) (Op.sound ro) checked
  refine ⟨n,path,?_⟩
  intro other agree
  obtain ⟨r,exec,gp⟩ := path agree
  exact ⟨_,exec,Call.post_actual entry out gp⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
