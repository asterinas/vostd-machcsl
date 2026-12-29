import M0.Certificates.Family.Mixed.Spec

/-! Compose the linked ISA path with a proof of both alternatives only
where the DTB may actually change. Each executed fixed span preserves
the same register and stack invariant used for the editable branches. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {book : List Scan} {img : Image} {src dt : File} {h : Mask} {c : Cut} {x : Step}
  {xs : List Step} {p : Script}

theorem Returned.final (ok : Returned c) (ms : Masks) : FinalFor ms (masked c ms) :=
  ⟨ok.1,ok.2.1,ok.2.2,rfl,rfl⟩

theorem Step.path (code : book.all Scan.checked = true) (scan : Agreement (scanMask src) src dt)
    (fixed : Agreement h src dt) (ms : Masks) (head : Step.check book img src h c x)
    (allowed : x.allowed src dt = true) :
    Path (data img dt) (masked c ms) (masked x.out (x.next src dt ms)) (x.blocks src dt) := by
  cases x with
  | choice r =>
    obtain ⟨q,run,last⟩ := Choice.execute code scan ms head allowed
    exact Path.trans run (preserveMasks (project last) _)
  | scan ref => exact preserveMasks (ScanRef.path code fixed head) ms
  | span parts q =>
    obtain ⟨u,path,last⟩ := part (framedCompatible fixed img) head
    exact preserveMasks (path.trans (project last)) ms
  | intersect q cpu => exact Intersection.Valid.path head scan ms

theorem Sequence.run (code : book.all Scan.checked = true) (ok : Sequence book img src h c xs)
    (scan : Agreement (scanMask src) src dt) (fixed : Agreement h src dt)
    (ms : Masks) (allowed : xs.all (Step.allowed src dt) = true) :
    ∃ t, Path (data img dt) (masked c ms) t (xs.map (Step.blocks src dt)).sum ∧
      FinalFor (xs.foldl (Step.next src dt) ms) t := by
  induction ok generalizing ms with
  | done post =>
    exact ⟨_,Path.weaken rfl rfl (fun _ h => h),post.final ms⟩
  | @more c x xs head _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at allowed
    obtain ⟨t,tail,post⟩ := ih (x.next src dt ms) allowed.2
    exact ⟨t,Path.trans (Step.path code scan fixed ms head allowed.1) tail,post⟩
  | @last c r head =>
    obtain ⟨t,run,last⟩ := Choice.execute code scan ms head (Bool.and_eq_true_iff.mp allowed).1
    exact ⟨_,run,last.final _⟩

theorem Script.verify (ok : p.valid img src) (scan : Agreement (scanMask src) src dt)
    (fixed : Agreement (mask src p.steps) src dt) (allow : p.supports src dt = true) :
    Verified img dt (p.blocks src dt) (p.result src dt) := by
  obtain ⟨allowed,_⟩ := Bool.and_eq_true_iff.mp allow
  obtain ⟨q,head,last⟩ := part (scan.features img) ok.2.1
  obtain ⟨t,tail,post⟩ := ok.2.2.run ok.1 scan fixed .initial allowed
  exact ⟨t,Path.trans (head.trans (project last)) tail,post⟩

theorem Step.same (a : Agreement (probeMask src) src dt) (clear : x.clear src = true) :
    x.allowed src dt = x.allowed src src ∧ x.enabled src dt = x.enabled src src ∧
      x.blocks src dt = x.blocks src src := by
  cases x with
  | span | intersect | scan => exact ⟨rfl,rfl,rfl⟩
  | choice r =>
    rw [Step.clear,decide_eq_true_eq] at clear
    simp only [Step.allowed,Step.enabled,Step.blocks,Choice.supports,Choice.blocks,Choice.enabled,
      stableHit a (r := r.toRound) (width := r.width) clear true,stableHit a (r := r.toRound) (width := r.width) clear false,true_and]
    rfl

theorem Script.evidence (ok : p.valid img src) (stable : p.stable src = true) :
    Family.FeatureProof img src (p.blocks src src) (p.result src src) := by
  intro dt a
  have fixed : Agreement (mask src p.steps) src dt :=
    ⟨a.size,a.header,fun j hj out => a.bytes j hj
      ⟨out.1,fun x hx => out.2 x (List.mem_append_left _ hx)⟩⟩
  simp only [Script.stable,Script.supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at stable
  obtain ⟨⟨allowed,active⟩,clear⟩ := stable
  have same (x : Step) (hx : x ∈ p.steps) := Step.same a (clear x hx)
  have eq : p.blocks src dt = p.blocks src src := by
    unfold Script.blocks
    congr 2
    exact List.map_congr_left (fun x hx => (same x hx).2.2)
  have fold (xs : List Step) (sub : xs ⊆ p.steps) (ms : Masks) :
      xs.foldl (Step.next src dt) ms = xs.foldl (Step.next src src) ms := by
    induction xs generalizing ms with
    | nil => rfl
    | cons x xs ih =>
      have en := (same x (sub List.mem_cons_self)).2.1
      have advanceEq : x.next src dt ms = x.next src src ms := by
        cases x <;> try rfl
        simp only [Step.enabled] at en
        simp only [Step.next,Choice.next,en]
      rw [List.foldl_cons,List.foldl_cons,advanceEq]
      exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _
  have result : p.result src dt = p.result src src := fold p.steps (fun _ h => h) _
  rw [← eq,← result]
  apply Script.verify ok a.toScan fixed
  simp only [Script.supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  obtain ⟨x,hx,en⟩ := active
  exact ⟨fun y hy => (same y hy).1.trans (allowed y hy),x,hx,(same x hx).2.1.trans en⟩

end M0.Runtime.Reloc.Feature.Mixed
