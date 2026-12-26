import M0.Runtime.Reloc.Run

/-! Check a long symbolic trace in bounded chunks. Freezing a model
records every backing register, including x0, and every known stack cell.
Intermediate values may be generated externally. Each equality between
two successive cuts is still checked by the kernel. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Cut where
  pc : PAddr
  regs : List Value
  cells : Cells

namespace Cut

def freeze (pc : PAddr) (s : Model) : Cut :=
  ⟨pc,List.ofFn (fun d : Fin 32 => s.regs (BitVec.ofFin d)),s.cells⟩

def model (c : Cut) : Model :=
  ⟨fun d => c.regs[d.toNat]?.getD (.lit 0),c.cells⟩

theorem thaw (pc : PAddr) (s : Model) : (freeze pc s).model = s := by
  cases s with
  | mk r cs =>
    unfold model freeze
    congr 1
    funext d
    have bound : d.toNat < 32 := d.isLt
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact bound),List.getElem_ofFn]
    rfl

variable [w : Stack.Window]

def advance (d : Data) (c : Cut) (n : Nat) : Option Cut :=
  (run program d c.pc c.model n).map fun (pc,s) => freeze pc s

variable {c t u : Cut} {d : Data} {a b : Nat}

theorem correct (h : advance d c a = some t) :
    run program d c.pc c.model a = some (t.pc,t.model) := by
  obtain ⟨⟨pc,s⟩,exec,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [thaw]; exact exec

theorem combine (h : advance d c a = some t) (k : advance d t b = some u) :
    advance d c (a+b) = some u := by
  have plus (pc : PAddr) (s : Model) (n : Nat) :
      run program d pc s (n+b) =
        (run program d pc s n).bind fun v => run program d v.1 v.2 b := by
    induction n generalizing pc s with
    | zero => simp [run]
    | succ n ih => rw [Nat.succ_add,run,run,Option.bind_assoc]; simp only [ih]
  rw [advance,plus,correct h,Option.bind_some]
  exact k

end Cut

end M0.Runtime.Reloc
