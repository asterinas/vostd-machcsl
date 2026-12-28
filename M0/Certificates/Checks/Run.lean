import M0.Certificates.Checks.Reads

/-! Symbolic execution for one compiled call of the child iterator.
The stack uses the same exact-width lookup, byte projection and
invalidation rules as Reloc. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

structure Fact where
  pos : Nat
  width : Nat
  value : Arg
  deriving DecidableEq

abbrev Facts := List Fact

def Fact.eval (p : Params) (c : Fact) : Cell := ⟨c.pos,c.width,c.value.eval p⟩

def Fact.put (c : Fact) (cs : Facts) : Facts :=
  c :: cs.filter fun d => c.pos + c.width ≤ d.pos || d.pos + d.width ≤ c.pos

def lookup (p n : Nat) : Facts → Option Arg
  | [] => none
  | c::cs => if c.pos = p ∧ c.width = n then some c.value else lookup p n cs

def narrow (p : Nat) : Facts → Option Arg
  | [] => none
  | c::cs =>
    if c.pos ≤ p ∧ p < c.pos + c.width then
      Arg.unary (fun x => (nthByte (trunc c.width x) (p-c.pos)).setWidth 64) c.value
    else narrow p cs

def peek (p n : Nat) (cs : Facts) :=
  if n = 1 then narrow p cs else lookup p n cs

def extend (op : Load) (x : Arg) : Option Arg :=
  match op with
  | .ld => some x
  | _ => Arg.unary (fun v => op.extend (trunc op.width v)) x

structure State where
  regs : Bank
  cells : Facts

/-- Exact comparison of boundary states, including the backing slot for x0. -/
def Same (s t : State) : Prop := (∀ i : Fin 32, s.regs (BitVec.ofFin i) = t.regs (BitVec.ofFin i)) ∧ s.cells = t.cells
instance (s t : State) : Decidable (Same s t) := by unfold Same; infer_instance

theorem Same.eq {s t : State} (h : Same s t) : s = t := by
  cases s; cases t
  exact congr (congrArg State.mk (funext fun d => h.1 d.toFin)) h.2

def State.eval (p : Params) (t : State) : Model := ⟨t.regs.eval p,t.cells.map (Fact.eval p)⟩

/- The shallow CPU scans and the deep memory discovery code share the
same executor. Select the window used by the corresponding Reloc call. -/
section
variable [Stack.Window]

def fetch (book : Footprint) (cs : Facts) (op : Load) (a : Arg) : Option Arg :=
  match a.fixed with
  | some (.lit va) =>
    if legal va op.width Stack.localBank && inStack va op.width then
      (peek (offset va) op.width cs).bind (extend op)
    else Probe.lookup book a op
  | _ => Probe.lookup book a op

def put (writable : Nat → Bool) (cs : Facts) (op : Store) (a v : Arg) : Option Facts :=
  match a.fixed with
  | some (.lit va) =>
    if legal va op.width Stack.localBank = true ∧ inStack va op.width = true ∧
        (List.range op.width).all (fun j => writable (offset va+j)) = true then
      some ((Fact.mk (offset va) op.width v).put cs)
    else none
  | _ => none

def act (book : Footprint) (writable : Nat → Bool) (pc npc : PAddr) (s : State) : Act → Option (PAddr × State)
  | .core op => (s.regs.core pc npc op).map fun (pf,r) => (pf,⟨r,s.cells⟩)
  | .alu rd op =>
    if rd = 0#5 then none else
      (s.regs.integer op).map fun x => (npc,⟨s.regs.set rd x,s.cells⟩)
  | .load op rd rs k => do
    if rd != 0#5 then
      let a ← (s.regs.get rs).add (.literal (k.signExtend 64))
      let x ← fetch book s.cells op a
      return (npc,⟨s.regs.set rd x,s.cells⟩)
    else none
  | .store op rs rt k => do
    let a ← (s.regs.get rs).add (.literal (k.signExtend 64))
    let cs ← put writable s.cells op a (s.regs.get rt)
    return (npc,⟨s.regs,cs⟩)
  | .jump rd k =>
    let pf := pc + BitVec.signExtend 64 k
    if pf.toNat % 2 = 0 then
      some (pf,if rd = 0#5 then s else ⟨s.regs.set rd (.literal npc),s.cells⟩)
    else none

def sites (book : Footprint) (writable : Nat → Bool) (pc : PAddr) (s : State) : List Site → Option (PAddr × State)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc then
      (act book writable i.pc (i.row.npc i.pc) s i.act).bind fun q => sites book writable q.1 q.2 xs
    else none

def step (book : Footprint) (writable : Nat → Bool) (pc : PAddr) (s : State) := do
  let b ← program.lookup pc
  let xs ← b.sites
  sites book writable pc s xs

def run (book : Footprint) (writable : Nat → Bool) (pc : PAddr) (s : State) : Nat → Option (PAddr × State)
  | 0 => some (pc,s)
  | n+1 => (step book writable pc s).bind fun q => run book writable q.1 q.2 n

end

/-- The first CPU needs 480 bytes at entry. The same reader can
start the shorter cpu-map traversal with its own lower bound. -/
def cpuRoom : Nat := 480
def followingRoom : Nat := cpuRoom - 400

/-- At the shortest displacement the first CPU starts at 536.
The next strings base at 4 modulo 8 after 480 bytes is 1020. -/
def namesBase : Nat := 1020

def start (f : Child.Frame) (initialRoom : Nat := cpuRoom) : State :=
  ⟨(((Bank.set Arg.reg 1 (.literal f.ret)).set 2 (.literal (Stack.addr f.sp))).set 10
    (.literal (Stack.addr f.out))).set 11 (.literal (Stack.addr f.cursor)),
    [⟨f.cursor,8,.ptr ⟨.body,0⟩⟩,⟨f.cursor+8,8,.lit ⟨.remaining,initialRoom⟩⟩,⟨f.cursor+72,1,.literal 0⟩,
     ⟨f.cursor+32,8,.literal KA.deviceTree⟩,⟨f.cursor+40,8,.ptr ⟨.outer,0⟩⟩,
     ⟨f.cursor+48,8,.lit ⟨.parentLen,0⟩⟩]⟩

def Answer (form : Form) (f : Child.Frame) (t : State) : Prop :=
  t.regs.get 1 = .literal f.ret ∧ t.regs.get 2 = .literal (Stack.addr f.sp) ∧
  t.regs.get 3 = .reg 3 ∧ t.regs.get 4 = .reg 4 ∧ t.regs.get 8 = .reg 8 ∧
  t.regs.get 9 = .reg 9 ∧ t.regs.get 18 = .reg 18 ∧
  (∀ d : Reg, 19 ≤ d.toNat → d.toNat ≤ 27 → t.regs.get d = .reg d) ∧
  lookup f.cursor 8 t.cells = some (.ptr ⟨.tail,24⟩) ∧
  lookup (f.cursor+8) 8 t.cells = some (.lit ⟨.tailRoom,followingRoom⟩) ∧
  lookup f.out 8 t.cells = some (.ptr ⟨.body,4⟩) ∧
  lookup (f.out+8) 8 t.cells = some (.literal (Ascii.idx form.length)) ∧
  lookup (f.out+16) 8 t.cells = some (.literal KA.deviceTree) ∧
  lookup (f.out+24) 8 t.cells = some (.ptr ⟨.body,12⟩) ∧
  lookup (f.out+32) 8 t.cells = some (.lit ⟨.remaining,cpuRoom - 12⟩)

instance (form : Form) (f : Child.Frame) (t : State) : Decidable (Answer form f t) := by
  unfold Answer
  infer_instance

end M0.Runtime.Reloc.Pattern
