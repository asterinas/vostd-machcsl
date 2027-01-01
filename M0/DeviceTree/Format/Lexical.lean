import M0.DeviceTree.DeviceTree

/-! A bounded reader for the DTSpec v0.4 structure block. Fields retain
their original payload offsets so the existing resource projection can
consume them without copying or interpreting values. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

inductive Symbol where
  | enter (name : Name)
  | leave
  | property (key : Name) (field : Field)
  | nop

structure Token where
  pos : Nat
  symbol : Symbol

inductive Head where
  | last
  | more (symbol : Symbol) (after : Nat)

/-- Decode one token at a file offset. FDT_END is represented by
`last` and has to exhaust exactly the declared structure block. -/
def read (dt : File) (h : Header) (j : Nat) : Option Head := do
  guard (j % 4 = 0 ∧ j+4 ≤ h.stop)
  match word dt j with
  | 1 =>
    let name ← cstr dt (j+4) (h.stop-(j+4))
    guard (align4 (j+5+name.length) ≤ h.stop)
    return .more (.enter name) (align4 (j+5+name.length))
  | 2 => return .more .leave (j+4)
  | 3 =>
    guard (j+12 ≤ h.stop)
    let size := word dt (j+4)
    let namePos := h.strings + word dt (j+8)
    guard (j+12+size ≤ h.stop && namePos < h.stringsEnd)
    let key ← cstr dt namePos (h.stringsEnd-namePos)
    guard (align4 (j+12+size) ≤ h.stop)
    return .more (.property key ⟨j+12,size⟩) (align4 (j+12+size))
  | 4 => return .more .nop (j+4)
  | 9 =>
    guard (j+4 = h.stop)
    return .last
  | _ => none

/-- The final FDT_END is compulsory and is never part of the node grammar. -/
def scan (dt : File) (h : Header) (j : Nat) : Nat → Option (List Token)
  | 0 => none
  | fuel+1 => do
    match ← read dt h j with
    | .last => return []
    | .more tok after => return ⟨j,tok⟩ :: (← scan dt h after fuel)

/-- A complete run of the token reader, independent of the fuel budget. -/
inductive TokenStream (dt : File) (h : Header) : Nat → List Token → Prop where
  | last {j : Nat} (done : read dt h j = some .last) : TokenStream dt h j []
  | step {j k : Nat} {sym : Symbol} {ts : List Token} (first : read dt h j = some (.more sym k))
      (rest : TokenStream dt h k ts) : TokenStream dt h j (⟨j,sym⟩ :: ts)

theorem scan_sound {ts : List Token} (ok : scan dt hdr j n = some ts) :
    TokenStream dt hdr j ts := by
  induction n generalizing j ts with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    obtain ⟨a,step,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases a with
    | last => cases ok;exact .last step
    | more sym k =>
      obtain ⟨rest,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact .step step (ih tail)

theorem TokenStream.scan_eq {ts : List Token} (s : TokenStream dt hdr j ts) (room : ts.length < n) :
    scan dt hdr j n = some ts := by
  induction s generalizing n with
  | last done =>
    cases n with
    | zero => omega
    | succ n => rw [scan,done];rfl
  | step first tail ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.length_cons] at room
      rw [scan,first]
      simp only [ih (n := n) (by omega),bind,Option.bind,pure]

end M0.Runtime.Fdt.Format
