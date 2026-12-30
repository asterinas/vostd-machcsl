import M0.Certificates.Family.Coverage
import M0.DeviceTree.Arguments.ArgPath
import M0.DeviceTree.Arguments.Diagnostic

/-! Reach a diagnostic PC before the parser's required return. A negative
certificate records the actual path and checks each instruction. The
absence of a continuation in the linked table only excludes a successful
certificate for this version of the table. It says nothing about behavior
after the diagnostic PC. -/
namespace M0.Runtime.Reloc.Rejected
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

section
variable [w : Stack.Window]

/-- A segment may end at the requested PC, but may not pass through it. -/
def segment (d : Data) (exit : PAddr) (pc : PAddr) (s : Model) : Nat → Option Cut
  | 0 => some (Cut.freeze pc s)
  | n+1 => if pc = exit then none else
    (step program d pc s).bind fun q => segment d exit q.1 q.2 n

def checked (d : Data) (exit : PAddr) (post : Cut → Prop) (c : Cut) :
    List (Nat × Cut) → Prop
  | [] => post (Cut.freeze c.pc c.model)
  | (n,t)::xs => segment d exit c.pc c.model n = some t ∧ checked d exit post t xs

variable {d : Data} {exit pc : PAddr} {n : Nat} {s : Model} {c t : Cut}
  {post : Cut → Prop} {pieces : List (Nat × Cut)}

theorem checked.cons (head : segment d exit c.pc c.model n = some t)
    (tail : checked d exit post t pieces) : checked d exit post c ((n,t)::pieces) :=
  ⟨head,tail⟩

/-- Expose the instruction boundary before a terminal branch. This is
only a proposal. Both resulting chunks still go through `checked`. -/
def splitLast (d : Data) (start : Cut) (xs : List (Nat × Cut)) (suffix : Nat) :
    Option (List (Nat × Cut)) := do
  let (len,last) :: earlier := xs.reverse | none
  guard (0 < suffix ∧ suffix < len)
  let before := (earlier.head?.map Prod.snd).getD start
  let middle ← Cut.advance d before (len-suffix)
  return earlier.reverse ++ [(len-suffix,middle),(suffix,last)]

private def CanReach (d : Data) (exit pc : PAddr) (s : Model) : Prop :=
  ∃ k q, run program d pc s k = some (exit,q)

private theorem segment_result (h : segment d exit pc s n = some t) :
    ((run program d pc s n).map fun x => Cut.freeze x.1 x.2) = some t ∧
      (CanReach d exit pc s → CanReach d exit t.pc t.model) := by
  induction n generalizing pc s with
  | zero =>
    cases Option.some.inj h
    exact ⟨rfl,by rw [Cut.thaw]; exact id⟩
  | succ n ih =>
    rw [segment] at h
    split at h
    case isTrue => contradiction
    rename_i neq
    obtain ⟨⟨p,u⟩,exec,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨advance,follow⟩ := ih rest
    refine ⟨?_,?_⟩
    · rw [run,exec,Option.bind_some]
      exact advance
    rintro ⟨k,q,runTo⟩
    apply follow
    cases k with
    | zero => exact (neq (Prod.mk.inj (Option.some.inj runTo)).1).elim
    | succ k =>
      rw [run,exec,Option.bind_some] at runTo
      exact ⟨k,q,runTo⟩

/-- Reuse any initial segment of a negative certificate as the input
to a structural execution proof. -/
theorem checked.take (h : checked d exit post c pieces) (i : Nat) (hi : i < pieces.length) :
    Cut.advance d c ((pieces.take (i+1)).map Prod.fst).sum = some pieces[i].2 := by
  induction pieces generalizing i c with
  | nil => cases hi
  | cons v xs ih =>
    obtain ⟨k,u⟩ := v
    obtain ⟨first,rest⟩ := h
    have head : Cut.advance d c k = some u := (segment_result first).1
    cases i with
    | zero => simpa using head
    | succ i =>
      have tail := ih rest i (by simpa using hi)
      simpa using Cut.combine head tail

theorem checked.result (h : checked d exit post c pieces)
    (halt : ∀ t, post t → t.pc ≠ exit ∧ program.lookup t.pc = none) :
    (∃ t, Cut.advance d c (pieces.map Prod.fst).sum = some t ∧ post t) ∧
      ∀ k t, Cut.advance d c k = some t → t.pc ≠ exit := by
  have main : (∃ t, Cut.advance d c (pieces.map Prod.fst).sum = some t ∧
      post t ∧ (CanReach d exit c.pc c.model → CanReach d exit t.pc t.model)) := by
    induction pieces generalizing c with
    | nil =>
      exact ⟨_,rfl,h,by rw [Cut.thaw]; exact id⟩
    | cons piece xs ih =>
      obtain ⟨n,t⟩ := piece
      obtain ⟨here,tail⟩ := h
      obtain ⟨u,rest,ok,follow⟩ := ih tail
      obtain ⟨head,first⟩ := segment_result here
      exact ⟨u,Cut.combine (show Cut.advance d c n = some t from head) rest,ok,follow ∘ first⟩
  obtain ⟨t,runTo,hit,follow⟩ := main
  refine ⟨⟨t,runTo,hit⟩,?_⟩
  intro k u exec pc
  have path := Cut.correct exec
  rw [pc] at path
  obtain ⟨l,q,endRun⟩ := follow ⟨_,_,path⟩
  obtain ⟨ne,missing⟩ := halt t hit
  cases l with
  | zero => exact ne (Prod.mk.inj (Option.some.inj endRun)).1
  | succ l => simp [run,step,missing] at endRun
end

open Diagnostic

def destination : Cause → PAddr
  | .unexpectedChild => sibling
  | .module .. => initrd

def observed (reason : Cause) (r : RegMap) : Prop :=
  match reason with
  | .unexpectedChild => r.get 12 = 1 ∧ r.get 13 = 0x02000000 ∧ r.get 14 = 0x01000000
  | .module first last => r.get 9 = first ∧ r.get 11 = last

/-- The observed discriminator must be present before we conclude
anything from an incomplete block table. -/
def invalid (reason : Cause) (c : Cut) : Prop :=
  c.pc = destination reason ∧
  match reason with
  | .unexpectedChild =>
    c.model.regs.get 12 = .lit 1 ∧ c.model.regs.get 13 = .lit 0x02000000 ∧
      c.model.regs.get 14 = .lit 0x01000000
  | .module first last => c.model.regs.get 9 = .lit first ∧ c.model.regs.get 11 = .lit last

theorem invalid.identify {c : Cut} {reason : Cause} (h : invalid reason c) :
    Diagnostic.identify c.pc c.model = some reason := by
  rw [h.1,Diagnostic.identify]
  cases reason with
  | unexpectedChild =>
    rw [destination,ite_eq_left rfl]
    unfold guard
    rw [ite_eq_left h.2]
    rfl
  | module first last =>
    rw [destination,ite_eq_right (by decide +kernel)]
    obtain ⟨_,lo,hi⟩ := h
    rw [lo,hi]
    rfl

def Prefix (reason : Cause) (img : Image) (dt : File) (pieces : List (Nat × Cut)) :=
  @checked Stack.Window.whole (Args.data img dt) M0.Args.returnPC (invalid reason) (Args.start dt) pieces

variable {reason : Cause} {img : Image} {dt : File} {pieces : List (Nat × Cut)}

theorem Prefix.result (h : Prefix reason img dt pieces) :
    (∃ c, @Cut.advance Stack.Window.whole (Args.data img dt) (Args.start dt)
      (pieces.map Prod.fst).sum = some c ∧ invalid reason c) ∧ ∀ k, ¬ Args.Verified img dt k := by
  letI : Stack.Window := .whole
  have halted : ∀ c, invalid reason c → c.pc ≠ M0.Args.returnPC ∧ program.lookup c.pc = none := by
    intro c bad
    rw [bad.1]
    cases reason <;> rw [destination] <;> exact ⟨by decide +kernel,by kernel_rfl⟩
  obtain ⟨hit,blocked⟩ := checked.result h halted
  refine ⟨hit,?_⟩
  rintro k ⟨c,exec,final⟩
  exact blocked k c exec final.1

theorem Prefix.rejects (h : Prefix reason img dt pieces) {r : Resources}
    (read : discover dt = some r) (nonempty : 0 < r.ids.length) :
    ¬ Family.Certifies img dt := by
  intro file
  obtain ⟨c⟩ := file r read nonempty
  exact h.result.2 c.args c.chosen

theorem Prefix.reaches (h : Prefix reason img dt pieces) [platform : Board]
    {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw) {allowHigh : Bool}
    (geom : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) (pieces.map Prod.fst).sum =
      some (destination reason,t) ∧ observed reason t.regs := by
  obtain ⟨c,run,pc,hit⟩ := h.result.1
  obtain ⟨e,u,path,_,_⟩ := Args.runTo i geom ok mapped run
  rw [pc] at path
  refine ⟨_,path,?_⟩
  cases reason with
  | unexpectedChild =>
    obtain ⟨token,expected,word⟩ := hit
    simp only [observed,Model.atFrame,Regs.eval_get,token,expected,word,Value.eval,and_self]
  | module first last =>
    obtain ⟨lo,hi⟩ := hit
    simp only [observed,Model.atFrame,Regs.eval_get,lo,hi,Value.eval,and_self]

end M0.Runtime.Reloc.Rejected
