import M0.Certificates.Family.Queries.SkipEnter.Properties.Loop
import M0.Certificates.Family.Queries.SkipReturn.Forest

/-! Parser resources are shared across siblings. Entering a child
shifts the cursor frame down by one level. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

open SkipReturn (lower Protects)

def Levels (d : Data) (dt : File) (mask : Mask) (cur : PAddr)
    (caller : Value) (limit : Nat) (enabled : Bool) : PAddr → Nat → Prop
  | _,0 => True
  | sp,n+1 => Parser d dt mask (lower sp) cur caller limit enabled ∧
      Levels d dt mask cur caller limit enabled (lower sp) n

theorem Levels.none : Levels d dt mask cur caller limit false sp depth := by
  induction depth generalizing sp with
  | zero => trivial
  | succ n ih => exact ⟨by intro bad; contradiction,ih⟩

theorem Protected.outer {xs ys : Cells} (h : Protected xs ys sp cur)
    (ord : Order sp) : Protects xs ys sp cur := by
  obtain ⟨a,b,c,e⟩ := ord
  intro p v hi
  exact h p v (by omega)

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
