import M0.Runtime.Reloc.Cells
import M0.Runtime.Stack.Window

/-! A checked window of the FDT, read-only ELF data and stack writes.
A symbolic read must find a complete cell or a permitted immutable load. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Data where
  text : Bytes
  size : Nat
  ro : Bytes
  writable : Nat → Bool
  extra : PAddr → Load → Option Value

variable [w : Stack.Window]

def bytes (st : Bytes) (m : Memory) := (⟨Stack.base,Stack.size,st⟩ : Span) :: m

def inStack (va : PAddr) (n : Nat) :=
  (Span.mk Stack.base Stack.size (fun _ => 0)).covers (physical va) n

def offset (va : PAddr) := (physical va).toNat - Stack.base.toNat

def inRO (va : PAddr) (n : Nat) :=
  (Span.mk initRoPA initRoSize (fun _ => 0)).covers (physical va) n

def roOffset (va : PAddr) := (physical va).toNat - initRoPA.toNat

def readable (d : Data) (k : PAddr) (n : Nat) : Bool :=
  (n == 1 || n == 8) && k.toNat % n == 0 && k.toNat+n ≤ d.size

def External (e : Env) (d : Data) (bank : RamBank) (frame : Bytes → Memory) : Prop :=
  ∀ st a op x, d.extra a op = some x →
    legal a op.width bank = true ∧
    ∃ v, access (physical a) op.width none (frame st) = some (v,frame st) ∧
      op.extend v = x.eval e

structure Reads (e : Env) (d : Data) (bank : RamBank) (frame : Bytes → Memory) : Prop where
  extra : External e d bank frame
  inside : Stack.localBank.Within bank
  text : ∀ st k n, readable d k n = true →
    legal (e.base+k) n bank = true ∧
    access (physical (e.base+k)) n none (frame st) =
      some (read d.text k.toNat n,frame st)
  ro : ∀ st a n, ¬ inStack a n = true → inRO a n = true →
    access (physical a) n none (frame st) = some (read d.ro (roOffset a) n,frame st)

abbrev Extra (e : Env) (d : Data) (bank : RamBank) (m : Memory) :=
  External e d bank (fun st => bytes st m)

abbrev Access (e : Env) (d : Data) (bank : RamBank) (m : Memory) :=
  Reads e d bank (fun st => bytes st m)

/-- The symbolic stack can occupy several concrete memory spans. An
aligned instruction of a supported width must access a single span. -/
def effect (st : Bytes) (off n : Nat) : Option (BitVec (8*n)) → Bytes
  | none => st
  | some v => write st off n v

structure Backing (e : Env) (d : Data) (bank : RamBank) (frame : Bytes → Memory)
    : Prop extends Reads e d bank frame where
  stack : ∀ st a n (v : Option (BitVec (8*n))),
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) → legal a n Stack.localBank = true →
    inStack a n = true →
    access (physical a) n v (frame st) =
      some (read st (offset a) n,frame (effect st (offset a) n v))

theorem Access.backing {e d bank m} (h : Access e d bank m) :
    Backing e d bank (fun st => bytes st m) := by
  refine ⟨h,?_⟩
  intro st a n v _ _ hit
  change (Span.mk Stack.base Stack.size st).covers (physical a) n = true at hit
  rw [bytes,access,ite_eq_left hit]
  cases v <;> rfl

def Allows (d : Data) (st t : Bytes) := ∀ j, d.writable j = false → t j = st j

omit w in
theorem Allows.refl (d : Data) (st : Bytes) : Allows d st st := fun _ _ => rfl

omit w in
theorem Allows.trans {d : Data} {st t u : Bytes} (a : Allows d st t) (b : Allows d t u) :
    Allows d st u := fun j hj => (b j hj).trans (a j hj)

variable {d : Data} {e : Env} {st : Bytes} {cs : Cells} {frame : Bytes → Memory} {bank : RamBank}

theorem Backing.legalAt (h : Backing e d bank frame) {a : PAddr} {n : Nat}
    (ok : Early.legal a n Stack.localBank = true) : Early.legal a n bank = true := by
  simp only [Early.legal,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1,h.inside.contains ok.2⟩

def fetch (d : Data) (cs : Cells) (op : Load) : Value → Option Value
  | .reg _ => none
  | .ptr k => if readable d k op.width then
      some (.lit (op.extend (read d.text k.toNat op.width))) else none
  | .lit a =>
    if legal a op.width Stack.localBank then
      if inStack a op.width then (peek (offset a) op.width cs).bind (extend op)
      else if inRO a op.width then some (.lit (op.extend (read d.ro (roOffset a) op.width)))
      else none
    else d.extra a op

theorem Backing.fetch (h : Backing e d bank frame) (mem : Match e st cs)
    {op : Load} {a x : Value} (ok : Reloc.fetch d cs op a = some x) :
    legal (a.eval e) op.width bank = true ∧
    ∃ v, access (physical (a.eval e)) op.width none (frame st) = some (v,frame st) ∧
      op.extend v = x.eval e := by
  cases a with
  | reg => cases ok
  | ptr k =>
    rw [Reloc.fetch] at ok
    split at ok
    · rename_i range
      cases ok
      obtain ⟨valid,load⟩ := h.text st k _ range
      exact ⟨valid,_,load,rfl⟩
    cases ok
  | lit a =>
    rw [Reloc.fetch] at ok
    split at ok
    case isFalse => exact h.extra st a op x ok
    rename_i valid
    refine ⟨h.legalAt valid,?_⟩
    split at ok
    · rename_i hit
      obtain ⟨y,found,ext⟩ := Option.bind_eq_some_iff.mp ok
      refine ⟨read st (offset a) op.width,?_,?_⟩
      · exact h.stack st a op.width none (by cases op <;> decide) valid hit
      rw [mem.peek found,extend_eq e ext]
    rename_i miss
    split at ok
    · rename_i hit
      cases ok
      exact ⟨_,h.ro st a _ miss hit,rfl⟩
    cases ok

end M0.Runtime.Reloc
