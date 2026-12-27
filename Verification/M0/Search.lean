import Verification.M0.Search.Initrd
import Verification.M0.Search.Arguments
import Verification.M0.Search.Reservations
import M0.Certificates.Family.Queries.Property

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

def argPlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Reloc.Args.data image dt) (count x .arguments) :=
  let fixed {n} (a : Checked Stack.Window.initial argsWrite n) :
      Plan dt (Reloc.Args.data image dt) n := Plan.fixed a p.normal
  let loop (a : Checked Stack.Window.initial argsWrite 114) :
      Plan dt (Reloc.Args.data image dt) (traversal x) :=
    Plan.sweep shallow_link x a p.bridge
  (((((fixed Arguments.entry).seq (loop Arguments.bridge1)).seq (fixed Arguments.middle)).seq
    (loop Arguments.bridge2)).seq (fixed Arguments.finish)).length (by simp only [count]; omega)

def argsFit (dt : File) :=
  accepts (s := .arguments) (argPlan dt) (Reloc.Args.start dt) (fun t => decide (Reloc.Args.Final t))

theorem arguments_ok {dt : File} (ok : argsFit dt = true) : Queries.arguments image dt = true :=
  sound shallow ok

section
local instance : Stack.Window := Stack.Window.deep

def initrdPlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Reserve.initData image dt) (count x .initramfs) :=
  let d := Reserve.initData image dt
  let a : Plan dt d 2583 := Plan.fixed Initrd.entry p.normal
  let b : Plan dt d (traversal x) := Plan.sweep deep_link x Initrd.bridge1 p.bridge
  let c : Plan dt d 1514 := Plan.fixed Initrd.finish p.normal
  ((a.seq b).seq c).length (by simp only [count]; omega)

def initrdFit (dt : File) :=
  accepts (s := .initramfs) (initrdPlan dt) Reserve.initStart Reserve.noInitrd

theorem initramfs_ok {dt : File} (ok : initrdFit dt = true) : Queries.initramfs image dt = true :=
  sound deep ok

open Reservations in
def reservePlan (dt : File) (x : Names) (p : Bindings) :
    Plan dt (Discover.data image dt) (count x .reservations) :=
  let d := Discover.data image dt
  let fixed {n} (a : Checked Stack.Window.deep deepWrite n) : Plan dt d n := Plan.fixed a p.normal
  let loop (a : Checked Stack.Window.deep deepWrite 114) : Plan dt d (traversal x) :=
    Plan.sweep deep_link x a p.bridge
  let irq := Property.plan dt d
  let pair (b : Checked Stack.Window.deep deepWrite 500) :=
    (irq.seq (Plan.fixed b p.between)).seq irq
  let middle := (((fixed middleFirst).seq (fixed middleRest)).seq (pair middleBetween)).seq (fixed middleLast)
  let finish := (((fixed exitFirst).seq (fixed exitRest)).seq (pair exitBetween)).seq (fixed exitLast)
  (((((fixed entry).seq (loop bridge1)).seq middle).seq (loop bridge2)).seq finish).length
    (by simp only [count]; omega)

def reserveFit (dt : File) :=
  accepts (s := .reservations) (reservePlan dt) (Reserve.start dt) Reserve.empty

theorem reservations_ok {dt : File} (ok : reserveFit dt = true) : Queries.reservations image dt = true :=
  sound deep ok

end
end M0.FileChecks
