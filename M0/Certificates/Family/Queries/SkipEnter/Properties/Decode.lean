import M0.Certificates.Family.Queries.SkipEnter.Properties.Items
import M0.Certificates.Family.Queries.Boundary

/-! A pure decoder for the exact structure fields and string-table
bytes touched by the property parser. Property values are skipped. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipProperty (Record used index budget)

namespace Items

def take (dt : File) (mask : Mask) (limit j : Nat) : Option (Nat × Nat) := do
  let key ← Fdt.cstr dt (SkipProperty.start dt j) (budget dt j)
  if mask.outside j 4 ∧ mask.outside (j+4) 8 ∧ j + used dt j ≤ limit ∧
      Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size ∧ index dt j < Fdt.word dt 32 ∧
      key.length < budget dt j ∧
      (∀ i : Fin key.length, (Dtb.byte dt (SkipProperty.start dt j + i.val)).toNat < 128) ∧
      mask.outside (SkipProperty.start dt j) (key.length+1) then
    return (j + used dt j,key.length)
  else none

omit [Stack.Window] in
theorem take_ok (size : limit ≤ dt.size) (tag : Fdt.word dt j = 3)
    (ok : take dt mask limit j = some (mid,len)) :
    ∃ key, Record dt mask limit j mid key ∧ key.length = len := by
  unfold take at ok
  obtain ⟨key,name,result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i accepted
    obtain ⟨word,fields,space,strings,inside,room,ascii,span⟩ := accepted
    cases result
    have bound : j+4 ≤ dt.size := by unfold used at space;omega
    exact ⟨key,⟨⟨bound,tag,fun i => Mask.sub word i.isLt⟩,fields,size,space,rfl,
      strings,inside,name,room,ascii,span⟩,rfl⟩
  cases result

def read (dt : File) (mask : Mask) (limit : Nat) (enabled : Bool) : Nat → Nat → Option Nat
  | 0,j => if enabled ∧ Fdt.word dt j = 3 then none else some j
  | n+1,j =>
    if enabled ∧ Fdt.word dt j = 3 then do
      let (mid,_) ← take dt mask limit j
      read dt mask limit enabled n mid
    else some j

omit [Stack.Window] in
theorem sound (size : limit ≤ dt.size)
    (ok : read dt mask limit enabled k j = some stop) : Items dt mask limit enabled j stop := by
  induction k generalizing j with
  | zero =>
    rw [read] at ok
    split at ok
    · cases ok
    cases ok
    exact .done
  | succ k ih =>
    rw [read] at ok
    split at ok
    · rename_i prop
      obtain ⟨⟨mid,len⟩,item,later⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨key,record,_⟩ := take_ok size prop.2 item
      exact .more prop.1 record (ih later)
    cases ok
    exact .done

end Items

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
