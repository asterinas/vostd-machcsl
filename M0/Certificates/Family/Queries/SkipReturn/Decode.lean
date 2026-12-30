import M0.Certificates.Family.Queries.SkipEnter.Properties.Decode
import M0.Certificates.Family.Queries.SkipReturn.Forest
import M0.Certificates.Family.Queries.Boundary

/-! Obtain the entire recursive input from bytes and the load mask alone. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

namespace Forest

omit [Stack.Window] in
theorem weaken {enabled : Bool} (h : Forest dt mask limit j stop depth enabled) (more : depth ≤ k) :
    Forest dt mask limit j stop k enabled := by
  induction h generalizing k with
  | done tail room => exact .done tail room
  | node tag label props _ _ child tail =>
    cases k with
    | zero => omega
    | succ k => exact .node tag label props (child (by omega)) (tail more)

/-- Read the opening label and all immediately following property records.
This is the same operation for the root call and for each child call. -/
def readHead (dt : File) (mask : Mask) (limit fuel j : Nat) (enabled : Bool) :
    Option (Fdt.Name × Nat) := do
  let key ← Fdt.cstr dt (j+4) (limit-(j+4))
  if j+4 ≤ limit ∧ mask.outside j 4 ∧ mask.outside (j+4) (key.length+1) ∧
      (∀ i : Fin key.length, (Dtb.byte dt (j+4 + i.val)).toNat < 128) then
    let atPos ← SkipEnter.Properties.Items.read dt mask limit enabled fuel (body j key)
    return (key,atPos)
  else none

omit [Stack.Window] in
theorem readHead_ok {enabled : Bool} {atPos : Nat} (size : limit ≤ dt.size)
    (tag : Fdt.word dt j = 1) (parsed : readHead dt mask limit k j enabled = some (key,atPos)) :
    Word dt mask j 1 ∧ Label dt mask j limit key ∧
      SkipEnter.Properties.Items dt mask limit enabled (body j key) atPos := by
  unfold readHead at parsed
  obtain ⟨name,cstr,rest⟩ := Option.bind_eq_some_iff.mp parsed
  split at rest
  · rename_i valid
    obtain ⟨enough,word,free,ascii⟩ := valid
    obtain ⟨pos,items,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact ⟨⟨by omega,tag,fun i => Mask.sub word i.isLt⟩,⟨cstr,ascii,free⟩,
      SkipEnter.Properties.Items.sound size items⟩
  cases rest

/-- Compute a closing offset and maximum additional stack depth. The
budget counts structure words. Neither the board nor code addresses
enter this decoder. -/
def read (dt : File) (mask : Mask) (limit : Nat) :
    Nat → Nat → (enabled : Bool := false) → Option (Nat × Nat)
  | 0,_,_ => none
  | n+1,j,enabled =>
    if Fdt.word dt j = 1 then do
      let (_,atPos) ← readHead dt mask limit n j enabled
      let child ← read dt mask limit n atPos enabled
      let rest ← read dt mask limit n (child.1+4) enabled
      return (rest.1,max (child.2+1) rest.2)
    else do
      let (stop,tag) ← Fdt.unpad dt j ((limit-j)/4)
      if tag = 2 ∧ mask.outside j (stop+4-j) then return (stop,0)
      else none

open private M0.Runtime.Reloc.Family.Queries.SkipTail.toTail from M0.Certificates.Family.Queries.Boundary

omit [Stack.Window] in
theorem sound {enabled : Bool} (size : limit ≤ dt.size)
    (parsed : read dt mask limit k j enabled = some (stop,depth)) :
    Forest dt mask limit j stop depth enabled := by
  induction k generalizing j stop depth with
  | zero => cases parsed
  | succ k ih =>
    rw [read] at parsed
    split at parsed
    · rename_i tag
      obtain ⟨⟨key,atPos⟩,header,rest⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨word,label,items⟩ := readHead_ok size tag header
      obtain ⟨⟨mid,m⟩,sub,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨endAt,n⟩,siblings,result⟩ := Option.bind_eq_some_iff.mp last
      cases result
      have child := ih sub
      have tail := ih siblings
      generalize bound : max (m+1) n = level
      cases level with
      | zero => omega
      | succ level => exact .node word label items (child.weaken (by omega)) (tail.weaken (by omega))
    obtain ⟨⟨last,tag⟩,scan,ok⟩ := Option.bind_eq_some_iff.mp parsed
    change (if tag = 2 ∧ mask.outside j (last+4-j) then some (last,0) else none) =
      some (stop,depth) at ok
    split at ok
    · rename_i passed
      obtain ⟨rfl,free⟩ := passed
      cases ok
      have bound := Fdt.unpad_bound scan
      have tail := M0.Runtime.Reloc.Family.Queries.SkipTail.toTail (kind := .endNode)
        scan (by omega) (Nat.le_refl _) free
      exact .done tail (by omega)
    cases ok

def decode (dt : File) (mask : Mask) (limit j : Nat) (enabled : Bool := false) :=
  read dt mask limit ((limit-j)/4) j enabled

omit [Stack.Window] in
theorem ofBytes {enabled : Bool} (size : limit ≤ dt.size)
    (parsed : decode dt mask limit j enabled = some (stop,depth)) :
    Forest dt mask limit j stop depth enabled :=
  sound size parsed

end Forest

end M0.Runtime.Reloc.Family.Queries.SkipReturn
