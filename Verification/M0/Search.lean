import Verification.M0.Search.Initrd
import Verification.M0.Search.Arguments
import Verification.M0.Search.Reservations
import M0.Certificates.Family.Queries.Property.Utf8
import M0.Certificates.Family.Queries.Root

/-! Apply the reusable proofs of the linked searches to a new device tree. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Pattern.Sweep
open M0.Artifact (image)
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

section
variable [w : Stack.Window] {dt : File} {d : Data} {s : Search}

def accepts (plan : (x : Names) → Bindings → Plan dt d (count x s))
    (start : Cut) (post : Cut → Bool) : Bool :=
  (names dt).any fun x => (bindings dt x).any fun p => ((plan x p).apply start).any post

theorem sound {plan : (x : Names) → Bindings → Plan dt d (count x s)}
    {start : Cut} {post : Cut → Bool} (pick : Cut → SiteProof w)
    (ok : accepts plan start post = true) :
    reached pick dt d start (schedule dt s) post = true := by
  rw [scheduled_eq]
  obtain ⟨x,hx,hit⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨p,_,hit⟩ := (Option.any_eq_true _ _).mp hit
  obtain ⟨t,ht,last⟩ := (Option.any_eq_true _ _).mp hit
  exact (Option.any_eq_true _ _).mpr ⟨x,hx,(Option.any_eq_true _ _).mpr ⟨t,(plan x p).sound ht,last⟩⟩
end

section
local instance : Stack.Window := .whole

def throughArguments (dt : File) (x : Names) (p : Bindings) :=
  let d := Reloc.Args.data image dt
  let target := Root.toChosen dt d rfl rfl .chosen x 168 Arguments.toChosen p.normal
  -- The exhausted iterator can leave a pointer or a negative
  -- length in a6. Neither a6 nor a7 is read before it is replaced.
  let saved (c : Cut) : Regs := fun i =>
    if i == 16 || i == 17 then c.model.regs i else .reg i
  let resume : Plan dt d 2581 := Plan.framed Arguments.resume p.normal saved
    (arguments_independent image dt) (fun _ ok => (Bool.and_eq_true_iff.mp ok).1)
  (target.seq (Chosen.firstLookup dt d rfl rfl x.chosen)).seq resume

/-- No key is saved after visiting an empty chosen node. In this case
reuse only the four slots required by the bridge. -/
def laterSweep (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Reloc.Args.data image dt) (traversal x) :=
  if x.chosen.isEmpty then
    Plan.sweepWith arguments_link x (Plan.withFrame Arguments.bridgeFrame p.bridge
      (fun _ ok => (Bool.and_eq_true_iff.mp ok).1))
  else Plan.sweep arguments_link x Arguments.bridge2 (Chosen.after dt x p.bridge true)

def argPlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Reloc.Args.data image dt) (count x .arguments) :=
  let fixed {n} (a : Checked Stack.Window.whole argsWrite n) :
      Plan dt (Reloc.Args.data image dt) n := Plan.fixed a p.normal
  let loop (a : Checked Stack.Window.whole argsWrite 114) :
      Plan dt (Reloc.Args.data image dt) (traversal x) :=
    Plan.sweep arguments_link x a p.bridge
  let d := Reloc.Args.data image dt
  let laterParams := Chosen.after dt x p.normal false
  let first := ((fixed Arguments.entry).seq (loop Arguments.bridge1)).seq (throughArguments dt x p)
  let more := laterSweep dt x p
  let finish := Root.toChosen dt d rfl rfl .chosen x 169 Arguments.finish laterParams
  (((first.seq more).seq finish).seq
    (Chosen.lookup dt d false rfl rfl x.chosen)).length (by simp only [count]; omega)

def argsFit (dt : File) :=
  accepts (s := .arguments) (argPlan dt) (Reloc.Args.start dt) (fun t => decide (Reloc.Args.Final t))

theorem arguments_ok {dt : File} (ok : argsFit dt = true) : Queries.arguments image dt = true :=
  sound argumentSites ok

end

section
local instance : Stack.Window := Stack.Window.deep

def initrdPlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Reserve.initData image dt) (count x .initramfs) :=
  let d := Reserve.initData image dt
  let a : Plan dt d 2583 := Plan.fixed Initrd.entry p.normal
  let b : Plan dt d (traversal x) := Plan.sweep deep_link x Initrd.bridge1 p.bridge
  let c := Root.toChosen dt d rfl rfl .chosen x 169 Initrd.finish p.normal
  (((a.seq b).seq c).seq (Chosen.lookup dt d false rfl rfl x.chosen)).length
    (by simp only [count]; omega)

def initrdFit (dt : File) :=
  accepts (s := .initramfs) (initrdPlan dt) Reserve.initStart Reserve.noInitrd

theorem initramfs_ok {dt : File} (ok : initrdFit dt = true) : Queries.initramfs image dt = true :=
  sound deep ok

/-- Reach the first property of a flat bus from the first property
of /chosen. Used by local checks at the property reader's entry. -/
def toSoc (dt : File) (x : Names) (second : Bool := false) :=
  (Property.Utf8.groupAt 26864 image dt x.chosen).seq
    (Property.Utf8.direct image dt (if second then 134 else 166))

/-- At the end of /chosen, use the split proof for a flat bus or
continue with the general preorder walk. Both compute a plan for
the specified number of blocks in the same masked execution. -/
def afterChosen (dt : File) (x : Names) (second : Bool) :
    Plan dt (Discover.data image dt) (x.afterBlocks second) :=
  if h : x.flat then
    let nextNode := Property.Utf8.direct image dt (if second then 134 else 166)
    (nextNode.seq (Property.Utf8.suffixOf image dt x)).length (by simp [Names.afterBlocks,h])
  else
    let walk := Root.walk dt (Discover.data image dt) rfl rfl (afterPass second) x.following
    (((Property.Utf8.direct image dt 4).seq walk).seq
      (Property.Utf8.direct image dt 9)).length (by simp [Names.afterBlocks,h])

def socPlan (dt : File) (x : Names) (pass : RootPass) (tail : Nat) (second : Bool)
    {n : Nat} (entry : Checked Stack.Window.deep deepWrite n) (p : Pattern.Params) :=
  let first := Root.toChosen dt (Discover.data image dt) rfl rfl pass x tail entry p
  (first.seq (Property.Utf8.groupAt 26864 image dt x.chosen)).seq (afterChosen dt x second)

open Reservations in
def reservePlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Discover.data image dt) (count x .reservations) :=
  let d := Discover.data image dt
  let fixed {n} (a : Checked Stack.Window.deep deepWrite n) : Plan dt d n := Plan.fixed a p.normal
  let loop (a : Checked Stack.Window.deep deepWrite 114) : Plan dt d (traversal x) :=
    Plan.sweep deep_link x a p.bridge
  let restart : Plan dt d 2585 := Plan.withFrame resume p.soc
    (fun _ ok => (Bool.and_eq_true_iff.mp ok).1)
  let middle := (socPlan dt x .memory (x.chosenTail false) false toChosen p.normal).seq restart
  let finish := socPlan dt x .reserved (x.chosenTail true) true toChosenAgain p.normal
  (((((fixed entry).seq (loop bridge1)).seq middle).seq (loop bridge2)).seq finish).length
    (by simp [count]; omega)

def reserveFit (dt : File) :=
  accepts (s := .reservations) (reservePlan dt) (Reserve.start dt) Reserve.empty

theorem reservations_ok {dt : File} (ok : reserveFit dt = true) : Queries.reservations image dt = true :=
  sound deep ok

end
end M0.FileChecks
