import M0.Certificates.Checks.Payload

/-! Compose the symbolic runs on the two sides of a variable-sized
property. A path records how many blocks remain from its header.
The count, input state, PC, bytes and both cursor stores are checked. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family Family.Queries.Property

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- The final property of the nested interrupt controller begins after
the padded compatible string list. Only the static prefix up to that
value and the final 24 bytes of this CPU record have fixed shape. -/
def controllerEnd (dt : File) (base : Nat) : Nat :=
  base + 360 + Fdt.align4 (Fdt.word dt (base+352)) + 24

def Params.cpu (p : Params) (dt : File) (base : Nat) : Params :=
  let bytes := Fdt.word dt (base+352)
  let tail := controllerEnd dt base - 24
  let left := Fdt.word dt 8 + Fdt.word dt 36 - tail - (followingRoom + 24)
  { p with
    delta := fun
      | .payload => min bytes (2^32-512)
      | .tail => min tail (2^32-512)
      | .tailRoom => min left (2^32-512)
      | a => p.delta a
    bound := by
      intro a
      cases a <;> first | exact p.bound _ | exact Nat.min_le_right _ _
    aligned := by
      rintro _ (rfl|rfl)
      · exact p.aligned _ (.inl rfl)
      · exact p.aligned _ (.inr rfl) }

/-- While reading the next CPU or cpu-map, preserve pointers into the
previous CPU independently of its size. -/
def Params.previous (p : Params) (dt : File) (base : Nat) : Params :=
  let left := Fdt.word dt 8 + Fdt.word dt 36 - base - cpuRoom
  { p with
    delta := fun
      | .prior => min base (2^32-512)
      | .priorRoom => min left (2^32-512)
      | a => p.delta a
    bound := by
      intro a
      cases a <;> first | exact p.bound _ | exact Nat.min_le_right _ _
    aligned := by
      rintro _ (rfl|rfl)
      · exact p.aligned _ (.inl rfl)
      · exact p.aligned _ (.inr rfl) }

def Payload.cpu (pos left : Word) (cursor : PAddr) : Payload :=
  ⟨pos,cursor,left,⟨.payload,0⟩,⟨.tail,0⟩,⟨.tailRoom,followingRoom + 24⟩,⟨0,0,0,6⟩⟩

/-- Header coordinates relative to the previous variable field. Each
base is the reference byte offset minus the cumulative padding bias.
The size, name, stores and exact post-state are checked by Payload.step. -/
def RootField.start : RootField → Nat
  | .compatible => 96
  | .model => 108
  | .poweroff => 188
  | .reboot => 264
  | .platform => 384

def RootField.stop : RootField → Nat
  | .compatible => 108
  | .model => 124
  | .poweroff => 200
  | .reboot => 276
  | .platform => 400

def RootField.previous : RootField → Option RootField
  | .compatible => none
  | .model => some .compatible
  | .poweroff => some .model
  | .reboot => some .poweroff
  | .platform => some .reboot

def Payload.field (f : RootField) (cursor : PAddr) : Payload :=
  let (base,roomAxis) := match f.previous with
    | none => (Axis.structOffset,Axis.extent)
    | some g => (.afterField g,.roomAfter g)
  ⟨⟨base,Ascii.idx f.start⟩,cursor,⟨roomAxis,Ascii.idx (namesBase-f.start)⟩,
    ⟨.fieldBytes f,0⟩,⟨.afterField f,Ascii.idx f.stop⟩,
    ⟨.roomAfter f,Ascii.idx (namesBase-f.stop)⟩,⟨0,0,0,if f = .model then 0 else 6⟩⟩

inductive Path where
  | plain
  | split (a : Payload) (last : Nat)
  | prepend (a : Payload) (before : Nat) (rest : Path)

namespace Path

/-- Split a root search around the five independently sized properties.
Each gap counts linked blocks after the preceding three-block header.
Different keys change the failed string comparison paths. -/
def root (cursor : PAddr) (first power restart bus : Nat) (rest : Path) : Path :=
  .prepend (.field .compatible cursor) first <|
  .prepend (.field .model cursor) 71 <|
  .prepend (.field .poweroff cursor) power <|
  .prepend (.field .reboot cursor) restart <|
  .prepend (.field .platform cursor) bus rest

/-- Redirect reads of the final property and closing tokens. The header
itself is read by Payload.valid. The index only selects a lookup bucket. -/
private def adapt (pos : Word) (q : Probe) : Option Probe := do
  let .ptr w := q.addr | return q
  if w.axis != pos.axis then return q
  let i := (w.low-pos.low).toNat
  if 4 ≤ i ∧ i < 12 then none
  else if 28 ≤ i ∧ i < 52 then
    return {q with addr := .ptr ⟨.tail,BitVec.ofNat 64 (i-28)⟩}
  else return q

def reads (path : Path) (book : Footprint) : Footprint :=
  match path with
  | .plain => book
  | .prepend a _ rest =>
    let keep (q : Probe) := match q.addr with
      | .ptr w => !(w.axis == a.pos.axis && 4 ≤ (w.low-a.pos.low).toNat &&
          (w.low-a.pos.low).toNat < 12)
      | _ => true
    rest.reads {book with buckets := book.buckets.map (·.filter keep)}
  | .split a _ =>
    ⟨fun
      | .ptr ⟨.tail,i⟩ => book.index (.ptr (a.pos.shift (28 + i)))
      | x => book.index x,
      book.buckets.map fun xs => xs.filterMap (adapt a.pos)⟩

section
variable [Stack.Window]

def valid (path : Path) (p : Params) (h : Mask) (d : Data) :=
  match path with
  | .plain => true
  | .split a _ => a.valid p h d
  | .prepend a _ rest => a.valid p h d && rest.valid p h d

def run (path : Path) (book : Footprint) (u : Nat → Bool) (pc : PAddr)
    (s : State) (n : Nat) : Option (PAddr × State) :=
  match path with
  | .plain => Pattern.run book u pc s n
  | .prepend a before rest => do
    guard (before+3 ≤ n)
    let (q,t) ← Pattern.run book u pc s before
    guard (q == Header.pc && decide (Same t (a.seed t)))
    rest.run book u Header.resume (a.finish t) (n-(before+3))
  | .split a last => do
    guard (3 ≤ last && last ≤ n)
    let (q,t) ← Pattern.run book u pc s (n-last)
    guard (q == Header.pc && decide (Same t (a.seed t)))
    Pattern.run book u Header.resume (a.finish t) (last-3)

variable {h : Mask} {d : Data} {s t : State} {pc pf : PAddr} {p : Params}
    {n : Nat} {book : Footprint} {u : Nat → Bool} {path : Path}

private theorem join {m : Nat} {q : PAddr} {x y z : Model}
    (before : Family.run h d pc x n = some (q,y))
    (after : Family.run h d q y m = some (pf,z)) :
    Family.run h d pc x (n+m) = some (pf,z) := by
  induction n generalizing pc x with
  | zero => cases before; rwa [Nat.zero_add]
  | succ n ih =>
    rw [Family.run] at before
    obtain ⟨⟨_,_⟩,step,tail⟩ := Option.bind_eq_some_iff.mp before
    rw [Nat.succ_add,Family.run,step,Option.bind_some]
    exact ih tail

theorem run_ok (write : d.writable = u) (obs : Probe.accepts book p h d = true)
    (ok : path.valid p h d = true) (hit : path.run book u pc s n = some (pf,t)) :
    Family.run h d pc (s.eval p) n = some (pf,t.eval p) := by
  induction path generalizing s pc n with
  | plain =>
    rw [run] at hit
    exact Pattern.run_ok write obs hit
  | prepend a before rest ih =>
    rw [run] at hit
    rw [valid] at ok
    obtain ⟨ok,tailOK⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,bounds,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨q,v⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,test,hit⟩ := Option.bind_eq_some_iff.mp hit
    have good : before+3 ≤ n := by simpa [guard] using bounds
    have ready : q = Header.pc ∧ Same v (a.seed v) := by simpa [guard] using test
    rw [ready.1] at first
    have head := Pattern.run_ok write obs first
    have mid := a.step p h d v ok ready.2
    have tail := ih tailOK hit
    exact Nat.add_sub_of_le good ▸ join (join head mid) tail
  | split a last =>
    rw [run] at hit
    rw [valid] at ok
    obtain ⟨_,bounds,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨q,v⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,test,hit⟩ := Option.bind_eq_some_iff.mp hit
    have good : 3 ≤ last ∧ last ≤ n := by simpa [guard] using bounds
    have ready : q = Header.pc ∧ Same v (a.seed v) := by simpa [guard] using test
    rw [ready.1] at first
    have head := Pattern.run_ok write obs first
    have mid := a.step p h d v ok ready.2
    have tail := Pattern.run_ok write obs hit
    rw [show n = n-last+3+(last-3) by omega]
    exact join (join head mid) tail

end
end Path
end M0.Runtime.Reloc.Pattern
