import M0.Certificates.Family.Guard
import Lean

/-! Evaluate static blocks on symbolic words. Reloc.Regs.write forces
every result through Nat.casesOn, which is useful for closed traces but
blocks reduction for an arbitrary file offset. Abstract that single
operation from the existing interpreter and use Value.force_eq. The
kernel checks equality with the original interpreter at each level. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Static
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxRecDepth 65536

private def write (npc : PAddr) (r : Regs) (d : Reg) (v : Option Value) : Option (PAddr × Regs) :=
  if d ≠ 0 then v.bind fun x => some (npc,r.set d x) else none

private theorem write_eq : write = Regs.write := by
  funext npc r d v
  simp only [Regs.write,write,Value.force_eq]

open Lean in
/-- Supply one declaration used by an existing definition as an argument. -/
elab "root_factor%" op:ident "[" dep:ident "]" : term => do
  let name ← realizeGlobalConstNoOverload op
  let arg ← realizeGlobalConstNoOverload dep
  let some body := (← getConstInfo name).value? | throwError "Expected a definition"
  Meta.withLocalDeclD `f (← getConstInfo arg).type fun f => do
    let e := body.replace fun x => if x.isConstOf arg then some f else none
    Meta.mkLambdaFVars #[f] e

private def simpleWith := root_factor% Regs.simple [Regs.write]
private def simple := @simpleWith @write
private theorem simple_eq : simple = Regs.simple := by
  rw [simple,write_eq]; rfl

private def coreWith := root_factor% Regs.core [Regs.simple]
private def core := @coreWith @simple
private theorem core_eq : core = Regs.core := by
  rw [core,simple_eq]; rfl

private def actWith := root_factor% Reloc.act [Regs.core]
private def instruction := @actWith @core
private theorem instruction_eq : @instruction = @Reloc.act := by
  rw [instruction,core_eq]; rfl

def sites [Stack.Window] (h : Mask) (d : Data) (pc : PAddr) (s : Model) :
    List Site → Option (PAddr × Model)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc ∧ permits h s i.act = true then
      (instruction d i.pc (i.row.npc i.pc) s i.act).bind fun q => sites h d q.1 q.2 xs
    else none

theorem sites_eq : @sites = @Family.sites := by
  funext w h d pc s xs
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih => simp only [sites,Family.sites,instruction_eq,ih]

private def stepWith := root_factor% Family.step [Family.sites]
def step := @stepWith @sites
theorem step_eq : @step = @Family.step := by
  rw [step,sites_eq]; rfl

def run [Stack.Window] (h : Mask) (d : Data) (pc : PAddr) (s : Model) :
    Nat → Option (PAddr × Model)
  | 0 => some (pc,s)
  | n+1 => (step h d pc s).bind fun q => run h d q.1 q.2 n

theorem run_eq : @run = @Family.run := by
  funext w h d pc s n
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih => simp only [run,Family.run,step_eq,ih]

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Static
