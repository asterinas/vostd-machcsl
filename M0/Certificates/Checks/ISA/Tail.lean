import M0.Certificates.Checks.ISA.TailSteps

/-! Instantiate the ISA tail by a list of checked transitions. The
proposed offsets, read footprints, and boundary states are all checked.
An empty or malformed suggestion gives no shortcut. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Tail

structure Part where
  segment : Segment
  params : Params
  valid : segment.checked = true

def Part.use (img : Image) (dt : File) (h : Family.Mask) (c : Cut) (u : Part) : Option Cut :=
  if same c (u.segment.initial.cut u.params) &&
      (Probe.accepts u.segment.reads u.params h (Feature.framed img dt) &&
       u.segment.path.valid u.params h (Feature.framed img dt)) then
    some (u.segment.final.cut u.params)
  else none

variable {img : Image} {dt : File} {h : Family.Mask} {c t q : Cut} {m n : Nat}

theorem Part.use_ok {u : Part} (ok : u.use img dt h c = some t) :
    Family.advance h (Feature.framed img dt) c u.segment.count = some t := by
  unfold use at ok
  split at ok <;> try contradiction
  rename_i hit
  obtain ⟨eq,obs⟩ := Bool.and_eq_true_iff.mp hit
  cases ok
  rw [same_eq eq]
  exact Segment.correct u.valid obs

theorem combine {d : Data} (x : Family.advance h d c n = some t)
    (y : Family.advance h d t m = some q) : Family.advance h d c (n+m) = some q := by
  obtain ⟨⟨pc,s⟩,r,rfl⟩ := Option.map_eq_some_iff.mp x
  obtain ⟨⟨pf,f⟩,k,rfl⟩ := Option.map_eq_some_iff.mp y
  rw [Cut.thaw] at k
  unfold Family.advance
  rw [Topology.run_append r k]
  rfl

def batch (img : Image) (dt : File) (h : Family.Mask) :
    Cut → List Part → Option (Nat × Cut)
  | _, [] => none
  | c, [u] => (u.use img dt h c).map (u.segment.count,·)
  | c, u::v::vs => do
    let t ← u.use img dt h c
    let r ← batch img dt h t (v::vs)
    return (u.segment.count+r.1,r.2)

theorem batch_ok {xs : List Part} (ok : batch img dt h c xs = some (n,t)) :
    Family.advance h (Feature.framed img dt) c n = some t := by
  induction xs generalizing c n with
  | nil => contradiction
  | cons u us ih =>
    cases us with
    | nil =>
      rw [batch] at ok
      obtain ⟨q,hit,e⟩ := Option.map_eq_some_iff.mp ok
      cases e
      exact Part.use_ok hit
    | cons v vs =>
      rw [batch] at ok
      obtain ⟨q,one,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨k,r⟩,two,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact combine (Part.use_ok one) (ih two)

/-- The saved CPU width stays live while scanning the topology. The
current cursor moves independently of the start of cpu-map. -/
private def atCore (dt : File) (base : Nat) (s : Child.Step) (pos : Nat) : Option Params :=
  let root := Fdt.word dt 8 + s.pos
  let cur := Fdt.word dt 8 + pos
  (parameters dt (cur-12) (Fdt.word dt 12 - 4) (Fdt.word dt 36 - pos - Topology.coreRoom)
    (dt.byte (cur+8) - 1) (dt.byte (cur+9) - 1) (dt.byte (cur+10) - 1)
    ((formAt dt base).length-5) 0 root (Fdt.word dt 36 - s.pos)).map (·.previous dt base)

private def rest (dt : File) (base : Nat) (s : Child.Step) (off : Bool) :
    Nat → List Form → Option (List Part)
  | j, [] => do
    let p ← atCore dt base s j
    return [⟨finish off,p,finish_ok off⟩]
  | j, f::fs => do
    let p ← atCore dt base s j
    let xs ← rest dt base s off (j+32) fs
    return ⟨core off f,p,core_ok off f⟩ :: xs

def route (dt : File) (off : Bool) (c : Cut) : Option (List Part) := do
  let i : Nat := if off then 11 else 24
  let some (Value.ptr x) := c.regs[i]? | none
  let base := x.toNat - (if off then 72 else 148)
  let root := controllerEnd dt base
  let pos := root - Fdt.word dt 8
  let s : Child.Step := ⟨0,pos,0,7,0⟩
  let first::fs := Topology.plan dt s | none
  let p ← parameters dt (root-400) (Fdt.word dt 12 - 4) (Fdt.word dt 36 - pos - followingRoom)
    (dt.byte (root+36) - 1) (dt.byte (root+37) - 1) (dt.byte (root+38) - 1)
    ((formAt dt base).length-5) 0
  let xs ← rest dt base s off (s.pos+60) fs
  return ⟨descend off first,p.previous dt base,descend_ok off first⟩ :: xs

def check (img : Image) (dt : File) (h : Family.Mask) (off : Bool) (c : Cut) :=
  (route dt off c).bind (batch img dt h c)

theorem check_ok {off : Bool} (ok : check img dt h off c = some (n,t)) :
    Family.advance h (Feature.framed img dt) c n = some t := by
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp ok
  exact batch_ok k

end Tail
end M0.Runtime.Reloc.Pattern.ISA
