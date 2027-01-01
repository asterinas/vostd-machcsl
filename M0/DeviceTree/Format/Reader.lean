import M0.DeviceTree.Format.Access

/-! Invert each syntactic step of the existing subroutine decoder.
The word count of the remaining structure bounds all recursive calls. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

namespace Reader

variable {limit start stop depth fuel : Nat}

def Fields (dt : File) (mask : Mask) (limit j start : Nat) : Prop :=
  ∀ n, (limit-j)/4 ≤ n → Items.read dt mask limit true n j = some start

def Children (dt : File) (mask : Mask) (limit j stop depth : Nat) : Prop :=
  ∀ n, (limit-j)/4 ≤ n → Forest.read dt mask limit n j true = some (stop,depth)

theorem fields_done (tag : word dt j ≠ 3) : Fields dt mask limit j j := by
  intro n _
  cases n <;> simp [Items.read,tag]

theorem fields_more (item : SkipProperty.Record dt mask limit j k key)
    (tag : mask.outside j 4) (tail : Fields dt mask limit k start) :
    Fields dt mask limit j start := by
  have accept : Items.take dt mask limit j = some (k,key.length) := by
    unfold Items.take
    rw [item.keyAt]
    simp only [bind,Option.bind_some]
    rw [ite_eq_left ⟨tag,item.fields,item.payload,item.strings,item.inTable,
      item.inside,item.ascii,item.span⟩]
    rw [item.endAt]
    rfl
  intro fuel room
  have limitOk := item.payload
  have used := item.endAt
  unfold SkipProperty.used at limitOk used
  cases fuel with
  | zero => omega
  | succ n =>
    rw [Items.read,ite_eq_left ⟨rfl,item.tag.value⟩,accept]
    exact tail n (by omega)

theorem opening (label : Label dt mask j limit key) (tag : mask.outside j 4)
    (props : Fields dt mask limit (SkipReturn.body j key) start)
    (enough : j+4 ≤ limit) (room : (limit-j)/4 ≤ fuel+1) :
    Forest.readHead dt mask limit fuel j true = some (key,start) := by
  have read := props fuel (by unfold SkipReturn.body; omega)
  unfold Forest.readHead
  rw [label.cstr]
  simp only [bind,Option.bind_some]
  rw [ite_eq_left ⟨enough,tag,label.span,label.ascii⟩,read]
  rfl

theorem overlap (front : mask.outside j 5)
    (back : mask.outside (j+4) (stop+4-(j+4))) : mask.outside j (stop+4-j) := by
  have combine (p : Hole) (a : p.outside j 5) (b : p.outside (j+4) (stop+4-(j+4))) :
      p.outside j (stop+4-j) := by
    unfold Hole.outside at *
    omega
  exact ⟨combine _ front.1 back.1,fun p mem => combine p (front.2 _ mem) (back.2 _ mem)⟩

theorem children_done (tag : word dt j = 2 ∨ word dt j = 4)
    (inside : j+4 ≤ limit) (pad : Fdt.unpad dt j ((limit-j)/4) = some (stop,2))
    (free : mask.outside j (stop+4-j)) : Children dt mask limit j stop 0 := by
  intro fuel enough
  cases fuel with
  | zero => omega
  | succ n =>
    have neq : ¬word dt j = 1 := by omega
    rw [Forest.read,ite_eq_right neq,pad]
    simp only [bind,Option.bind_some]
    rw [ite_eq_left ⟨trivial,free⟩]
    rfl

theorem children_more {mid h : Nat} (tag : word dt j = 1)
    (clear : mask.outside j 4) (label : Label dt mask j limit key)
    (props : Fields dt mask limit (SkipReturn.body j key) start)
    (child : Children dt mask limit start mid h)
    (tail : Children dt mask limit (mid+4) stop depth)
    (fits : j+4 ≤ start) (room : start ≤ mid) (size : mid+4 ≤ limit) :
    Children dt mask limit j stop (max (h+1) depth) := by
  intro fuel enough
  cases fuel with
  | zero => omega
  | succ n =>
    rw [Forest.read,ite_eq_left tag,opening label clear props (by omega) enough]
    simp only [bind,Option.bind_some]
    rw [child n (by omega)]
    simp only [Option.bind_some]
    rw [tail n (by omega)]
    rfl

end Reader

end M0.Runtime.Fdt.Format
