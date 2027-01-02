import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Link
import M0.Certificates.Family.Queries.SkipFeature.Lookup.Call

/-! The first component of a nonempty child name. For the scalar branch
the prefix up to a one-byte separator is returned and both iterator
indices are updated. A final unmatched component sets the done byte. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped ByteScan SkipTail

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {h : Mask} {d : Data} {c t : Cut} {hit : Bool}

structure Call where
  object : PAddr
  ret : PAddr
  pos : Nat
  width : Nat
  key : PAddr

def arguments (d : Data) (c : Cut) : Option Call := do
  let .lit obj := c.model.regs.get 10 | none
  let .lit ret := c.model.regs.get 1 | none
  let some (.ptr p) := Reloc.lookup (offset (obj+16)) 8 c.cells | none
  let some (.lit width) := Reloc.lookup (offset (obj+24)) 8 c.cells | none
  let some (.lit key) := fetch d c.cells .lbu (.lit (obj+48)) | none
  return ⟨obj,ret,p.toNat,width.toNat,key⟩

def Call.entry (a : Call) (d : Data) (c : Cut) : Prop :=
  0 < a.width ∧ a.width < 16 ∧ c.pc = KA.isaNext ∧ c.model.regs.get 1 = .lit a.ret ∧
  c.model.regs.get 10 = .lit a.object ∧
  Iterator.word c.cells (a.object+0) (.lit 0) ∧
  Iterator.word c.cells (a.object+8) (.lit (addr a.width)) ∧
  Iterator.word c.cells (a.object+16) (.ptr (addr a.pos)) ∧
  Iterator.word c.cells (a.object+24) (.lit (addr a.width)) ∧
  Iterator.word c.cells (a.object+32) (.lit 0) ∧
  Iterator.word c.cells (a.object+40) (.lit (addr a.width)) ∧
  fetch d c.cells .lbu (.lit (a.object+48)) = some (.lit a.key) ∧
  fetch d c.cells .lbu (.lit (a.object+56)) = some (.lit 1) ∧
  fetch d c.cells .lbu (.lit (a.object+65)) = some (.lit 0)

def Call.post (a : Call) (d : Data) (c t : Cut) (hit : Bool) (len : Nat) : Prop :=
  t.pc = jumpPc a.ret ∧
  t.model.regs.get 10 = .ptr (addr a.pos) ∧
  t.model.regs.get 11 = .lit (addr len) ∧
  Iterator.word t.cells (a.object+0) (.lit (if hit then addr (len+1) else 0)) ∧
  Iterator.word t.cells (a.object+32) (.lit (if hit then addr (len+1) else addr a.width)) ∧
  fetch d t.cells .lbu (.lit (a.object+65)) = some (.lit (if hit then 0 else 1)) ∧
  t.model.regs.get 3 = c.model.regs.get 3 ∧
  ∀ i : Reg, preserved i = true → t.model.regs i = c.model.regs i

instance (a : Call) (d : Data) (c : Cut) : Decidable (a.entry d c) := by
  unfold Call.entry Iterator.word
  infer_instance

instance (a : Call) (d : Data) (c t : Cut) (hit : Bool) (len : Nat) :
    Decidable (a.post d c t hit len) := by
  unfold Call.post Iterator.word
  haveI : ∀ i : Reg, Decidable (preserved i = true → t.model.regs i = c.model.regs i) :=
    fun i => by infer_instance
  haveI : Decidable (∀ i : Reg, preserved i = true → t.model.regs i = c.model.regs i) :=
    by infer_instance
  infer_instance

def enterBlocks := 6
def exitBlocks (hit : Bool) := if hit then 10 else 3

def invoke (h : Mask) (d : Data) (c : Cut) : Option (Call × Bool × Cut) := do
  let a ← arguments d c
  guard (a.entry d c)
  let u ← Family.advance h d c enterBlocks
  guard (u.pc = start)
  let (n,v) ← ByteScan.apply h d (Loop.split 0).start u.model ⟨.split a.key,.tree,a.pos,0,a.width⟩
  let hit := v.pc == (Loop.split 0).hit
  let t ← Family.advance h d (redirect v) (exitBlocks hit)
  if a.post d c t hit (n/2) then return (a,hit,t)
  else none

/-- The result is the first component, with the next iterator position,
the preserved registers and the exact linked execution. The two
adapter lengths are fixed by the branch above, independent of the name. -/
theorem invoked {p : Call} (ok : invoke h d c = some (p,hit,t)) :
    ∃ q, p.entry d c ∧ First p.key d.text p.pos p.width q ∧
      hit = matched q ∧ p.post d c t hit (length p.width q) ∧
      Family.advance h d c (enterBlocks + q.blocks p.width + exitBlocks hit) = some t := by
  unfold invoke at ok
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i entry
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i pc
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨n,v⟩,scan,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  obtain ⟨last,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i post
  cases ok
  obtain ⟨⟨q,first,cost,branch,len⟩,part⟩ := checked scan
  rw [Nat.sub_zero] at cost len
  refine ⟨q,entry,first,branch,?_,?_⟩
  · rwa [← len]
  have mid : Family.advance h d u n = some (redirect v) := by
    rw [Family.advance,Cut.thaw] at part
    rw [Family.advance,pc]
    exact part
  rw [← cost,advance_split,advance_split,head,Option.bind_some,mid,Option.bind_some]
  exact tail

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
