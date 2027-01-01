import M0.DeviceTree.Format.Slice

/-! One direct component below the root, as used by fdt 0.1.5's
/chosen, /memory and /cpus lookups. This models the internal direct
search before the public find_node method tries aliases. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

namespace Library

inductive Outcome where
  | found (pos : Nat)
  | missing
  | stopped (g : Gap)
  | unexpected (g : Gap)
  | incomplete
  deriving DecidableEq, Repr

def matchesName (target actual : Name) : Bool :=
  if target.contains 64 then target == actual else actual.takeWhile (· != 64) == target

/-- Only completed calls enter this list. If the next call fails, its
first incompatible boundary stays in the outcome. -/
structure Visit where
  pos : Nat
  name : Name
  stop : Nat
  depth : Nat
  deriving DecidableEq, Repr

structure Report where
  outcome : Outcome
  calls : List Visit := []
  deriving DecidableEq, Repr

def Report.push (r : Report) (v : Visit) : Report := {r with calls := v :: r.calls}

/-- Leading padding after the root name is skipped. Once a property
or child is consumed, padding exits the corresponding contiguous loop.
The first matching child succeeds before its body has been visited. -/
def seek (hdr : Header) (target : Name) : Nat → Bool → List Token → Report
  | 0,_,_ => {outcome := .incomplete}
  | _+1,_,[] => {outcome := .incomplete}
  | _+1,_,⟨_,.leave⟩ :: _ => {outcome := .missing}
  | n+1,_,⟨_,.property _ _⟩ :: ts => seek hdr target n false ts
  | n+1,true,⟨_,.nop⟩ :: ts => seek hdr target n true ts
  | n+1,false,⟨pos,.nop⟩ :: ts =>
    match gap pos ts with
    | some g => {outcome := .stopped g}
    | none => seek hdr target n false ts
  | n+1,_,⟨pos,.enter name⟩ :: ts =>
    if matchesName target name then {outcome := .found pos}
    else
      match skip 0 ts with
      | .returned rest =>
        let inner := ts.take (ts.length-rest.length)
        (seek hdr target n false rest).push ⟨pos,name,position hdr rest - 4,peak inner⟩
      | .unexpected g => {outcome := .unexpected g}
      | .incomplete => {outcome := .incomplete}

def direct (hdr : Header) (target : Name) : List Token → Report
  | ⟨_,.nop⟩ :: ts => direct hdr target ts
  | ⟨_,.enter []⟩ :: ts => seek hdr target ts.length true ts
  | _ => {outcome := .incomplete}

variable {s : Scope} {xs : List Token} {target : Name}

/-- The sibling branch either succeeds without invoking skip, identifies
the first incompatible nested NOP, or advances past the entire subtree. -/
theorem seek_child (body : Body {} xs) (target name : Name) (pos fuel : Nat)
    (leading : Bool) (suffix : List Token) :
    seek hdr target (fuel+1) leading (⟨pos,.enter name⟩ :: (xs ++ suffix)) =
      if matchesName target name then {outcome := .found pos}
      else
        match firstGap xs with
        | some g => {outcome := .unexpected g}
        | none => (seek hdr target fuel false suffix).push
            ⟨pos,name,position hdr suffix - 4,peak xs⟩ := by
  rw [seek,skip_append body]
  cases firstGap xs <;> simp [afterClose]

def query (dt : File) (target : String) (fill : Fill := .zero) : Option Outcome :=
  (decode dt fill).map fun doc => (direct doc.hdr (ascii target) doc.tokens).outcome

end Library

end M0.Runtime.Fdt.Format
