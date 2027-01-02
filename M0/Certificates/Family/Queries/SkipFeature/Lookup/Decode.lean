import M0.Certificates.Family.Queries.SkipFeature.Lookup.Spec

/-! A property query decodes just enough of the structure and strings
blocks to decide a hit or miss. Rejecting a query leaves the existing
checked instruction path available. No machine state is recorded here. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

def decode (f : Frame) (d : Data) (dt : File) (mask : Mask) (limit : Nat) :
    Nat → Nat → Option (Nat × Option Nat)
  | 0,_ => none
  | fuel+1,j =>
    if j+4 ≤ limit ∧ mask.outside j 4 then
      let tag := Fdt.word dt j
      if tag = 1 ∨ tag = 2 then some (0,none)
      else if tag = 4 then decode f d dt mask limit fuel (j+4)
      else if tag = 3 then do
        let (stop,len) ← Items.take dt mask limit j
        if matchesKey f d dt j len then return (1,some j)
        let (n,result) ← decode f d dt mask limit fuel stop
        return (n+1,result)
      else none
    else none

theorem decode_sound (size : limit ≤ dt.size)
    (found : decode f d dt mask limit k j = some (n,q)) : Search f d dt mask limit j n q := by
  induction k generalizing j n q with
  | zero => cases found
  | succ k ih =>
    rw [decode] at found
    split at found <;> try contradiction
    rename_i enough
    have word : Word dt mask j (Fdt.word dt j) :=
      ⟨Nat.le_trans enough.1 size,rfl,fun i => Mask.sub enough.2 i.isLt⟩
    dsimp only at found
    split at found
    · rename_i tag
      cases found
      exact .absent enough.1 tag word
    split at found
    · rename_i nop
      rw [nop] at word
      exact .pad word (ih found)
    split at found <;> try contradiction
    rename_i tag
    obtain ⟨⟨mid,len⟩,item,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨key,record,rfl⟩ := Items.take_ok size tag item
    dsimp only at rest
    split at rest
    · rename_i hit
      cases rest
      exact .found record hit
    rename_i miss
    obtain ⟨⟨m,q⟩,later,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact .more record (Bool.eq_false_iff.mpr miss) (ih later)

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
