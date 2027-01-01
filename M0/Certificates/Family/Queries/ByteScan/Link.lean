import M0.Certificates.Family.Queries.ByteScan.Proof
import M0.Certificates.Family.Queries.Segments.Proof

/-! Infer the current slice from the machine registers. A match or
an exhausted search yields the exact continuation, including its PC.
An unsuitable cursor simply leaves the ordinary guarded step in charge. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteScan
open MachCSL

structure Cursor where
  loop : Loop
  src : Storage
  pos : Nat
  used : Nat
  capacity : Nat

def Loop.limit (l : Loop) (r : Regs) : Option PAddr :=
  match l with
  | .property | .skip => (r.get 10).literal.map Neg.neg
  | .child pad => (r.get 23).literal.map (· - pad - 4)
  | .head _ => (r.get 15).literal.map Neg.neg
  | .stem | .split _ | .finishAligned _ => (r.get 12).literal.map Neg.neg
  | .indexed => (r.get 12).literal
  | .tail => (r.get 16).literal.map Neg.neg

def Storage.parse : Value → Option (Storage × PAddr)
  | .ptr k => some (.tree,k)
  | .lit a => some (.image,a)
  | .reg _ => none

def inferCursor (pc : PAddr) (s : Model) : Option Cursor := do
  let l ←
    if pc == Loop.skip.start then some Loop.skip
    else if pc == (Loop.child 0).start then (s.regs.get 25).literal.map Loop.child
    else if pc == Loop.stem.start then some Loop.stem
    else if pc == Loop.property.start then some Loop.property
    else if pc == Loop.indexed.start then some Loop.indexed
    else if pc == Loop.tail.start then some Loop.tail
    else if pc == (Loop.split 0).start then (s.regs.get 19).literal.map Loop.split
    else if pc == (Loop.head 0).start then (s.regs.get 10).literal.map Loop.head
    else if pc == (Loop.finishAligned 0).start then (s.regs.get 10).literal.map Loop.finishAligned
    else none
  let (src,p) ← Storage.parse (s.regs.get l.cursor)
  let n ← (s.regs.get l.counter).literal
  let total ← l.limit s.regs
  match l with
  | .indexed => return ⟨l,src,p.toNat+n.toNat,n.toNat,total.toNat⟩
  | _ => return ⟨l,src,p.toNat,(-n).toNat,total.toNat⟩

theorem preserve {r : Regs} {i : Binary.Reg} {v : Value} (known : r i = v) :
    r.set i v = r := by
  funext j
  by_cases h : j = i <;> simp [Regs.set,h,known]

private def setupOK (l : Loop) (r : Regs) (total : Nat) : Bool :=
  match l with
  | .property | .skip => decide (r 10 = .lit (Node.Name.count total))
  | .child pad => decide (r 23 = .lit (pad + BitVec.ofNat 64 total + 4) ∧ r 25 = .lit pad)
  | .tail => decide (r 16 = .lit (Node.Name.count total))
  | .indexed => decide (r 12 = .lit (BitVec.ofNat 64 total))
  | .stem => decide (r 12 = .lit (Node.Name.count total) ∧ r 13 = .lit 64)
  | .head delim => decide (r 15 = .lit (Node.Name.count total) ∧ r 10 = .lit delim)
  | .finishAligned delim => decide (r 12 = .lit (Node.Name.count total) ∧ r 10 = .lit delim)
  | .split delim => decide (r 12 = .lit (Node.Name.count total) ∧ r 19 = .lit delim)

private theorem setup_eq {l : Loop} {r : Regs} {total : Nat}
    (ok : setupOK l r total = true) : l.setup r total = r := by
  cases l <;> simp only [setupOK,decide_eq_true_eq,Loop.setup] at ok ⊢
  · exact preserve ok
  · exact preserve ok
  · rw [preserve ok.1,preserve ok.2]
  · rw [preserve ok.1,preserve ok.2]
  · exact preserve ok
  · exact preserve ok
  · rw [preserve ok.1,preserve ok.2]
  · rw [preserve ok.1,preserve ok.2]
  · rw [preserve ok.1,preserve ok.2]

/-- Refuse to search beyond the immutable span before evaluating a
literal query. The proof still validates each individual machine load. -/
def Storage.contains (src : Storage) (j n : Nat) : Bool :=
  match src with
  | .tree => true
  | .image => inRO (BitVec.ofNat 64 j) n

private def Cursor.ready (c : Cursor) (pc : PAddr) (r : Regs) : Bool :=
  pc == c.loop.start && setupOK c.loop r c.capacity &&
    decide (r c.loop.counter = .lit (c.loop.index c.used) ∧
      r c.loop.cursor = c.src.address (c.loop.base c.pos c.used))

private theorem Cursor.state {c : Cursor} {pc : PAddr} {s : Model}
    (ok : c.ready pc s.regs = true) :
    Cut.freeze pc s = Cut.freeze c.loop.start
      (c.loop.frame c.src s c.pos c.used c.capacity (s.regs c.loop.dst)) := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨eq,setup⟩,n,p⟩ := ok
  rw [eq,Loop.frame,setup_eq setup,preserve n,preserve p,preserve (i := c.loop.dst) (r := s.regs) rfl]

variable [Stack.Window]

/-- A single interval suffices for the DTB mask. A literal address
must select the ELF span at every load, never the stack or an extra cell. -/
def Storage.check (src : Storage) (h : Mask) (j n : Nat) : Bool :=
  match src with
  | .tree => decide (h.outside j n)
  | .image => (List.range n).all fun i => Storage.image.valid h (j + i)

theorem Storage.permits {src : Storage} {h : Mask} {j n : Nat}
    (ok : src.check h j n = true) (k : Nat) (lo : j ≤ k) (hi : k < j+n) :
    src.valid h k = true := by
  cases src with
  | tree =>
    have sub := Mask.sub (show h.outside j n from of_decide_eq_true ok) (j := k-j) (by omega)
    rw [Nat.add_sub_of_le lo] at sub
    exact decide_eq_true sub
  | image =>
    rw [check,List.all_eq_true] at ok
    have v := ok (k-j) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le lo] at v

def apply (h : Mask) (d : Data) (pc : PAddr) (s : Model) (c : Cursor) : Option (Nat × Cut) :=
  let left := c.capacity - c.used
  if decide (c.used < c.capacity ∧ c.capacity < 2^64 ∧ d.size < 2^64 ∧ c.pos + left ≤ c.src.limit d) &&
      (c.ready pc s.regs && c.src.contains c.pos left) then
    let ans := search (c.src.text d) c.loop.test c.pos left
    if c.src.check h c.pos (ans.bytes left) then
      let (pf,t) := c.loop.finish c.src s c.pos c.used c.capacity left ans
      some (ans.blocks left,Cut.freeze pf t)
    else none
  else none

theorem sound {h : Mask} {d : Data} {pc : PAddr} {s : Model} {c : Cursor} {n : Nat} {q : Cut}
    (ok : apply h d pc s c = some (n,q)) :
    Family.advance h d (Cut.freeze pc s) n = some q := by
  dsimp only [apply] at ok
  split at ok <;> try contradiction
  rename_i start
  obtain ⟨bounds,state⟩ := Bool.and_eq_true_iff.mp start
  obtain ⟨room,width,small,within⟩ := of_decide_eq_true bounds
  split at ok <;> try contradiction
  rename_i clear
  have path := run (h := h) (d := d) c.loop c.src s (s.regs c.loop.dst)
    (j := c.pos) (used := c.used) (left := c.capacity-c.used)
    (by omega) (by omega) width small within (Storage.permits clear)
  cases ok
  rw [Cursor.state (Bool.and_eq_true_iff.mp state).1,Family.advance,Cut.thaw]
  exact congrArg (Option.map fun x => Cut.freeze x.1 x.2) path

def rule (h : Mask) (d : Data) : Segments.Rule h d where
  apply pc s := (inferCursor pc s).bind (apply h d pc s)
  sound := by
    intro pc s n q ok
    obtain ⟨c,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact sound ok

end M0.Runtime.Reloc.Family.Queries.ByteScan
