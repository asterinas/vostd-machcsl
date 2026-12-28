import M0.Certificates.Family.Canonical.Parts
import M0.Certificates.Checks.ISA.MaskUpdate
import M0.Certificates.Family.Statuses
import M0.Certificates.Family.ProbeProof

/-! Structural induction for any nonempty sequence of status offsets.
The checks concern file observations, the two mask updates and joins.
Only the last slot reads the topology. There is no trace search here. -/
namespace M0.Runtime.Reloc.Feature.Canonical
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family Pattern Pattern.ISA

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def lead (img : Image) (src : File) (pos : Nat) :=
  match Lead.applyAt img src (scanMask src) start with
  | none => false
  | some t => same t (first src) && covers (first src) (invariant (beginAt src pos) false)

def disabled (img : Image) (src : File) (i : Nat) (rest : List Nat) :=
  let path := toNext src i rest.isEmpty true
  visible img (paint src i false) (branchMask src i) (beginAt src i) path &&
    covers (endpoint path) (joinAt src i rest)

def enabled (img : Image) (src : File) (i : Nat) :=
  let path := inspect src i
  visible img (paint src i true) (branchMask src i) (beginAt src i) path &&
    (binding src i false).any MaskUpdate.valid

private theorem updates {src : File} {i : Nat} (img : Image)
    (ok : (binding src i false).any MaskUpdate.valid = true) :
    let a := endpoint (inspect src i)
    let b := returnAt src i
    (update img src a b false && update img src a b true) = true := by
  obtain ⟨p,h,good⟩ := (Option.any_eq_true _ _).mp ok
  dsimp only
  unfold inspect returnAt atSlot
  rw [h]
  exact Bool.and_eq_true_iff.mpr ⟨(MaskUpdate.update_eq img src p false).trans good,
    (MaskUpdate.update_eq img src p true).trans good⟩

def continued (img : Image) (src : File) (i : Nat) (rest : List Nat) :=
  let path := toNext src i rest.isEmpty false
  visible img src (scanMask src) (returnAt src i) path &&
    covers (endpoint path) (joinAt src i rest)

def slot (img : Image) (src : File) (i : Nat) (rest : List Nat) :=
  decide (40 ≤ i) && disabled img src i rest && enabled img src i && continued img src i rest

def scan (img : Image) (src : File) : List Nat → Bool
  | [] => false
  | [i] => slot img src i [] && decide (Final (invariant (joinAt src i []) true))
  | i::j::rest => slot img src i (j::rest) && scan img src (j::rest)

def accepts (img : Image) (src : File) (is : List Nat) :=
  lead img src (is.headD 0) && scan img src is

variable {img : Image} {src : File} {i j : Nat} {is : List Nat}

theorem slot_ok (ok : slot img src i is = true) :
    (round src i is).valid img src (beginAt src i) := by
  obtain ⟨head,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨head,b⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨lo,a⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨s,x⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨t,y⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨u,z⟩ := Bool.and_eq_true_iff.mp c
  refine ⟨of_decide_eq_true lo,?_,?_,?_⟩
  · exact check s x
  · exact check t (updates img y)
  · exact check u z

theorem scan_ok (ok : scan img src is = true) :
    Loop img src (beginAt src (is.headD 0)) (rounds src is) := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    cases is with
    | nil =>
      rw [scan,Bool.and_eq_true] at ok
      have done := of_decide_eq_true ok.2
      exact .step (slot_ok ok.1) (.done done)
    | cons j js =>
      rw [scan,Bool.and_eq_true] at ok
      exact .step (slot_ok ok.1) (ih ok.2)

theorem sound (ok : accepts img src is = true) : (plan src is).valid img src := by
  obtain ⟨prefixOk,body⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,scan_ok body⟩
  unfold lead at prefixOk
  split at prefixOk <;> try contradiction
  rename_i t hit
  obtain ⟨eq,post⟩ := Bool.and_eq_true_iff.mp prefixOk
  rw [same_eq eq] at hit
  exact singleton (Lead.applyAt_ok hit) post

theorem positions_rounds (src : File) (is : List Nat) :
    (rounds src is).map Round.pos = is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [rounds,List.map_cons,ih]; rfl

/-- File edits need only the status offsets. -/
def edit (on : Nat → Bool) (base : File) : List Nat → File
  | [] => base
  | i::rest => paint (edit on base rest) i (on i)

theorem edit_eq (on : Nat → Bool) (base src : File) (is : List Nat) :
    edit on base is = assign on base (rounds src is) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [rounds,edit,assign,ih]; rfl

def ordered (src : File) (is : List Nat) : Prop :=
  (∀ i ∈ is, 40 ≤ i ∧ i + 5 ≤ src.size ∧ (⟨i,5⟩ : Hole) ∈ (scanMask src).fields) ∧
    is.Pairwise (fun i j => i + 5 ≤ j)

instance (src : File) (is : List Nat) : Decidable (ordered src is) := by
  unfold ordered
  infer_instance

theorem slots (ok : ordered src is) : Slots src (plan src is).rounds := by
  have eq : (plan src is).rounds.map Round.pos = is := positions_rounds _ _
  obtain ⟨bounds,order⟩ := ok
  rw [← eq,List.pairwise_map] at order
  exact ⟨fun r hr => bounds r.pos (eq ▸ List.mem_map_of_mem hr),order⟩

/-- No external plan, branch traces, join states or fixed CPU count
are arguments to the status theorem. -/
theorem allStatuses (on : Nat → Bool) {base : File}
    (ok : accepts img src is = true) (order : ordered src is)
    (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base)
    (active : ∃ i ∈ is, on i = true) :
    let dt := edit on base is
    Verified img dt ((plan src is).blocks src dt) := by
  obtain ⟨i,mem,enabled⟩ := active
  rw [← positions_rounds src is] at mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  rw [edit_eq on base src is]
  exact Plan.forAllStatuses on (sound ok) a hs hp (slots order) ⟨r,hr,enabled⟩

/-- Split only the kernel reductions. These lemmas split a Boolean
input check at adjacent offsets, without proposing machine states. -/
theorem more (one : slot img src i (j::is) = true) (rest : scan img src (j::is) = true) :
    scan img src (i::j::is) = true := by
  rw [scan,one,rest]

theorem last (one : slot img src i [] = true)
    (post : Final (invariant (joinAt src i []) true)) :
    scan img src [i] = true := by
  rw [scan,one,decide_eq_true post]

theorem step (bound : 40 ≤ i) (off : disabled img src i is = true)
    (on : enabled img src i = true) (back : continued img src i is = true) :
    slot img src i is = true := by
  simp [slot,off,on,back,bound]

def offsets (src : File) := (positions src).getD []

def layout (src : File) : Plan := plan src (offsets src)

/-- The dynamic length uses the name widths, the choice at each
position and the number of cores in the terminal topology. -/
def branchCost (src dt : File) : List Nat → Nat
  | [] => 0
  | i::is =>
    let n := if hit src dt i true then
      cost (inspect src i) + 4 + cost (toNext src i is.isEmpty false)
    else cost (toNext src i is.isEmpty true)
    n + branchCost src dt is

def blocks (src dt : File) (is : List Nat) := Lead.count (Lead.form src) + branchCost src dt is

theorem blocks_eq (src dt : File) (is : List Nat) :
    blocks src dt is = (plan src is).blocks src dt := by
  have body : branchCost src dt is = ((rounds src is).map (Round.blocks src dt)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [branchCost,rounds,List.map_cons,List.sum_cons,ih]
      simp only [Round.blocks,Round.enabled,round,length,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
  simp only [blocks,body,Plan.blocks,plan,length,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]

/-- The file determines the complete list of slots. -/
def compatible (img : Image) (src : File) :=
  accepts img src (offsets src) && decide (ordered src (offsets src))

theorem fromFile (on : Nat → Bool) {base : File}
    (ok : compatible img src = true) (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base)
    (active : ∃ i ∈ offsets src, on i = true) :
    let dt := edit on base (offsets src)
    Verified img dt (blocks src dt (offsets src)) := by
  obtain ⟨valid,order⟩ := Bool.and_eq_true_iff.mp ok
  dsimp only
  rw [blocks_eq]
  exact allStatuses on valid (of_decide_eq_true order) a hs hp active

macro "check_isa_slots" : tactic =>
  `(tactic| (
    unfold accepts
    refine Bool.and_eq_true_iff.mpr ⟨by as_aux_lemma => kernel_rfl,?_⟩
    repeat' refine more (by
      refine step (by decide +kernel) ?_ ?_ ?_
      all_goals as_aux_lemma => kernel_rfl) ?_
    refine last (by
      refine step (by decide +kernel) ?_ ?_ ?_
      all_goals as_aux_lemma => kernel_rfl) (by decide +kernel)))

end M0.Runtime.Reloc.Feature.Canonical
