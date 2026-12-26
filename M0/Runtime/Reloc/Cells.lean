import M0.Runtime.Reloc.Regs

/-! Finite stack facts at byte offsets. Writes invalidate every overlapping
fact before the new value becomes available. A stored pointer keeps its
relocation when loaded as a full word. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def trunc (n : Nat) (v : PAddr) := v.extractLsb' 0 (8*n)

theorem trunc8 (v : PAddr) : trunc 8 v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [trunc,hi]

theorem storeValue (op : Store) (v : PAddr) : op.value v = trunc op.width v := by
  cases op <;> first | rfl | exact (trunc8 v).symm

structure Cell where
  pos : Nat
  width : Nat
  value : Value

abbrev Cells := List Cell

def Cell.agrees (e : Env) (st : Bytes) (c : Cell) :=
  read st c.pos c.width = trunc c.width (c.value.eval e)

def Cell.disjoint (c d : Cell) : Bool :=
  c.pos + c.width ≤ d.pos || d.pos + d.width ≤ c.pos

def Cell.put (c : Cell) (cs : Cells) : Cells := c :: cs.filter (disjoint c)
def Cell.apply (e : Env) (c : Cell) (st : Bytes) :=
  write st c.pos c.width (trunc c.width (c.value.eval e))

def Match (e : Env) (st : Bytes) (cs : Cells) := ∀ c ∈ cs, c.agrees e st

theorem Match.put {e : Env} {st : Bytes} {cs : Cells} (h : Match e st cs) (c : Cell) :
    Match e (c.apply e st) (c.put cs) := by
  intro d hd
  simp only [Cell.put,List.mem_cons,List.mem_filter] at hd
  rcases hd with rfl|⟨hd,away⟩
  · apply bv_eq_of_bytes
    intro j hj
    rw [nth_read _ _ _ _ hj,Cell.apply,write,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have eq := h d hd
  change read st d.pos d.width = _ at eq
  rw [Cell.agrees,← eq]
  apply bv_eq_of_bytes
  intro j hj
  change (decide (c.pos+c.width ≤ d.pos) || decide (d.pos+d.width ≤ c.pos)) = true at away
  simp only [Bool.or_eq_true,decide_eq_true_eq] at away
  rw [nth_read _ _ _ _ hj,nth_read _ _ _ _ hj,Cell.apply,write,ite_eq_right (by omega)]

def lookup (p n : Nat) : Cells → Option Value
  | [] => none
  | c::cs => if c.pos = p ∧ c.width = n then some c.value else lookup p n cs

theorem Match.lookup {e : Env} {st : Bytes} {cs : Cells} (h : Match e st cs)
    {p n : Nat} {x : Value} (found : Reloc.lookup p n cs = some x) :
    read st p n = trunc n (x.eval e) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [Reloc.lookup] at found
    split at found
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases found
      exact h c List.mem_cons_self
    exact ih (fun d hd => h d (List.mem_cons_of_mem c hd)) found

/-- A narrow read from a known word may use an interior byte. -/
def narrow (p : Nat) : Cells → Option Value
  | [] => none
  | c::cs =>
    if c.pos ≤ p ∧ p < c.pos + c.width then
      Value.unary (fun x => (nthByte (trunc c.width x) (p-c.pos)).setWidth 64) c.value
    else narrow p cs

theorem Match.narrow {e : Env} {st : Bytes} {cs : Cells} (h : Match e st cs)
    {p : Nat} {x : Value} (found : Reloc.narrow p cs = some x) :
    read st p 1 = trunc 1 (x.eval e) := by
  induction cs with
  | nil => cases found
  | cons c cs ih =>
    rw [Reloc.narrow] at found
    split at found
    · rename_i inside
      have he := Value.unary_eq e _ found
      have word : read st c.pos c.width = _ := h c List.mem_cons_self
      rw [← he,← word,nth_read _ _ _ _ (by omega),Nat.add_sub_of_le inside.1]
      simp [trunc,Early.read]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [hj,show j < 64 by omega]
    exact ih (fun d hd => h d (List.mem_cons_of_mem c hd)) found

def peek (p n : Nat) (cs : Cells) :=
  if n = 1 then narrow p cs else lookup p n cs

theorem Match.peek {e : Env} {st : Bytes} {cs : Cells} (h : Match e st cs)
    {p n : Nat} {x : Value} (found : Reloc.peek p n cs = some x) :
    read st p n = trunc n (x.eval e) := by
  unfold Reloc.peek at found
  split at found
  · subst n
    exact h.narrow found
  exact h.lookup found

def extend (op : Load) (x : Value) : Option Value :=
  match op with
  | .ld => some x
  | _ => Value.unary (fun v => op.extend (trunc op.width v)) x

theorem extend_eq (e : Env) {op : Load} {x y : Value} (h : extend op x = some y) :
    op.extend (trunc op.width (x.eval e)) = y.eval e := by
  cases op <;> simp only [extend] at h
  all_goals first | exact Value.unary_eq e _ h | cases h; exact trunc8 _

end M0.Runtime.Reloc
