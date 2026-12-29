import M0.Certificates.Family.Queries.Property.Blocks
import M0.Certificates.Checks.Sound
import M0.Certificates.Family.Substitution

/-! Symbolic execution across a property with an unknown length. The
entry and the next cursor can use independent symbolic words. A check
against the file connects them through the actual three header blocks. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family Family.Queries.Property
open Node.Property (Four)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

structure Payload where
  pos : Word
  cursor : PAddr
  left : Word
  size : Word
  tail : Word
  rest : Word
  name : Four

namespace Payload

variable [Stack.Window] (a : Payload) (p : Params) (h : Mask) (d : Data)

def read : Header :=
  let pos := a.pos.eval p
  let b := fun i => d.text (pos.toNat + i)
  ⟨pos,a.cursor,a.left.eval p,KA.deviceTree,⟨b 4,b 5,b 6,b 7⟩,a.name⟩

def fits : Bool :=
  let z := a.read p d
  let r := z.remaining - z.padded
  z.sizeSteps.all (Effect.valid h d) && z.nameSteps.all (Effect.valid h d) &&
    z.cursorSteps.all (Effect.valid h d) && decide (a.size.eval p = z.len ∧
      a.tail.eval p = z.pos + 12 + z.padded ∧ a.rest.eval p = r ∧ z.remaining.ult r = false)

def seed (s : State) : State :=
  {s with regs := s.regs |>.set 10 (.ptr a.pos) |>.set 11 (.literal a.cursor)
    |>.set 12 (.literal KA.deviceTree) |>.set 14 (.lit a.left)}

def finish (s : State) : State :=
  let name := a.name
  let xs := (Fact.mk (offset (a.cursor+0)) 8 (.ptr a.tail)).put s.cells
  ⟨s.regs |>.set 1 (.literal (rv_pc% KA.nodeProperty [86]))
    |>.set 5 (.literal ((name.raw &&& 65280) <<< 8))
    |>.set 6 (.literal 8589934588) |>.set 9 (.lit a.size)
    |>.set 10 (.literal KA.deviceTree) |>.set 11 (.literal ((name.assembled <<< 32) >>> 32))
    |>.set 12 (.literal KA.deviceTree) |>.set 13 (.lit a.rest) |>.set 14 (.literal (-1))
    |>.set 15 (.ptr a.tail) |>.set 16 (.literal name.partialWord)
    |>.set 17 (.literal (name.raw <<< 24)) |>.set 18 (.ptr (a.pos.shift 12)),
    (Fact.mk (offset (a.cursor+8)) 8 (.lit a.rest)).put xs⟩

private def cursorCells (z : Header) (s : Model) :=
  let tail := z.pos + 12 + z.padded
  let rest := z.remaining - z.padded
  let mask : PAddr := (if z.remaining.ult rest then 1 else 0) + (-1)
  let xs := (Cell.mk (offset (z.cursor+0)) 8 (.ptr tail)).put s.cells
  (Cell.mk (offset (z.cursor+8)) 8 (.lit (rest &&& mask))).put xs

omit [Stack.Window] in
private theorem model_ext {a b : Model} (r : a.regs = b.regs) (c : a.cells = b.cells) : a = b := by
  cases a; cases b; cases r; cases c; rfl

private theorem cells_size (z : Header) (s : Model) : (z.afterSize s).cells = s.cells := by rfl
private theorem cells_name (z : Header) (s : Model) : (output s z.nameSteps).cells = s.cells := by rfl
private theorem cells_cur (z : Header) (s : Model) : (output s z.cursorSteps).cells = cursorCells z s := by
  unfold Header.cursorSteps cursorCells
  dsimp only
  generalize z.remaining - z.padded = rest
  generalize z.pos + 12 + z.padded = t
  rfl
private theorem cells_eq (z : Header) (s : Model) : cursorCells z s = (z.finish s).cells := by
  rw [Header.finish,cells_cur]
  change _ = (Cell.mk _ 8 _).put ((Cell.mk _ 8 _).put (z.afterName s).cells)
  rw [Header.afterName,cells_name,cells_size]
  rfl

private def closed : Effect → Bool
  | .core _ (.reg _) | .direct _ (.reg _) => false
  | _ => true

private theorem transport (r : Regs) (xs : List Effect) (s t : Model)
    (ok : xs.all closed = true)
    (eq : s.regs = Substitution.regs r t.regs) :
    (output s xs).regs = Substitution.regs r (output t xs).regs := by
  induction xs generalizing s t with
  | nil => exact eq
  | cons x xs ih =>
    obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp ok
    refine ih (x.out s) (x.out t) tail ?_
    cases x with
    | core rd v | direct rd v =>
      cases v <;> first | contradiction | simp only [Effect.out,eq,Substitution.set,Substitution.value]
    | _ => simp only [Effect.out,eq,Substitution.set,Substitution.value]

private def free : State := ⟨Arg.reg,[]⟩

private theorem header_map (z : Header) (s : Model) :
    (z.finish s).regs = Substitution.regs s.regs (z.finish (free.eval p)).regs := by
  apply transport _ _ _ _ (by rfl)
  apply transport _ _ _ _ (by rfl)
  apply transport _ _ _ _ (by rfl)
  simp only [Header.seed,Substitution.set,Substitution.value]
  rfl

private theorem finish_map (s : State) :
    ((a.finish s).eval p).regs = Substitution.regs (s.eval p).regs ((a.finish free).eval p).regs := by
  simp only [finish,State.eval,Bank.set_eval,Arg.eval,Substitution.set,Substitution.value]
  rfl

/-- Check the register result once with free variables. The transport
lemma above lets the check apply to the actual caller, including registers
whose values are themselves symbolic file addresses. -/
def valid := a.fits p h d && decide (∀ i : Fin 32,
  ((a.finish free).eval p).regs (BitVec.ofFin i) =
    ((a.read p d).finish (free.eval p)).regs (BitVec.ofFin i))

theorem finish_ok (s : State) (ok : a.valid p h d = true) :
    (a.finish s).eval p = (a.read p d).finish (s.eval p) := by
  obtain ⟨fits,regs⟩ := Bool.and_eq_true_iff.mp ok
  apply model_ext
  · rw [finish_map,header_map p]
    exact congrArg _ (funext fun i => (of_decide_eq_true regs) i.toFin)
  obtain ⟨_,fields⟩ := Bool.and_eq_true_iff.mp fits
  obtain ⟨size,tail,rest,wrapped⟩ := of_decide_eq_true fields
  rw [← cells_eq]
  simp only [cursorCells,finish,State.eval,put_eval,Fact.eval,Arg.eval,tail,rest,wrapped,
    Bool.false_eq_true,ite_false]
  rw [show ((0 : PAddr) + (-1)) = BitVec.allOnes 64 by decide,BitVec.and_allOnes]
  rfl
theorem step (s : State) (ok : a.valid p h d = true) (input : Same s (a.seed s)) :
    Family.run h d Header.pc (s.eval p) 3 = some (Header.resume, (a.finish s).eval p) := by
  have seed_eq : (a.seed s).eval p = (a.read p d).seed (s.eval p) := by
    simp only [State.eval, seed, Header.seed, Bank.set_eval, Arg.literal, Arg.eval, Word.const_eval]
    rfl
  have ready : s.eval p = (a.read p d).seed (s.eval p) :=
    (congrArg (State.eval p) input.eq).trans seed_eq
  rw [finish_ok a p h d s ok]
  obtain ⟨fits,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,_⟩ := Bool.and_eq_true_iff.mp fits
  obtain ⟨v,cursor⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨size,name⟩ := Bool.and_eq_true_iff.mp v
  let z := a.read p d
  have first := z.size_ok (s.eval p) h d size
  rw [← ready] at first
  rw [Family.run,first,Option.bind_some,Family.run,z.name_ok _ h d name,Option.bind_some,
    Family.run,z.cursor_ok _ h d cursor,Option.bind_some]
  rfl

end Payload
end M0.Runtime.Reloc.Pattern
