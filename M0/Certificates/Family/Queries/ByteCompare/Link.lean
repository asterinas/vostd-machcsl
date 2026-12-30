import M0.Certificates.Family.Queries.ByteCompare.Proof
import M0.Certificates.Family.Queries.ByteScan.Link

/-! Reconstruct a comparison directly from the call frame. Neither
the node path nor a successful match is required for this segment. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteCompare
open MachCSL M0.Early Allocation.Processors ByteScan

def Input.parse (v : Value) : Option Input :=
  (Storage.parse v).map fun (src,p) => ⟨src,p.toNat⟩

structure Call where
  p : Input
  q : Input
  n : Nat
  ret : PAddr

def inferCall (r : Regs) : Option Call := do
  let p ← Input.parse (r.get 10)
  let q ← Input.parse (r.get 11)
  let len ← (r.get 12).literal
  let ret ← (r.get 1).literal
  return ⟨p,q,len.toNat,ret⟩

private def Call.ready (c : Call) (pc : PAddr) (r : Regs) : Prop :=
  (pc = KA.memcmp ∨ pc = Compare.nextPC (Ascii.idx c.n)) ∧
  r 1 = .lit c.ret ∧ r 10 = c.p.addr ∧ r 11 = c.q.addr ∧ r 12 = .lit (Ascii.idx c.n)

private instance (c : Call) (pc : PAddr) (r : Regs) : Decidable (c.ready pc r) := by
  unfold Call.ready
  infer_instance

variable [Stack.Window]

def apply (h : Mask) (d : Data) (pc : PAddr) (s : Model) (c : Call) : Option (Nat × Cut) :=
  if decide (c.ready pc s.regs ∧ c.n < 2^64 ∧ d.size < 2^64 ∧
      c.p.pos + c.n ≤ c.p.src.limit d ∧ c.q.pos + c.n ≤ c.q.src.limit d) &&
      (c.p.src.contains c.p.pos c.n && c.q.src.contains c.q.pos c.n) then
    let ans := search d c.p c.q c.n
    let seen := ans.bytes c.n
    if c.p.src.check h c.p.pos seen && c.q.src.check h c.q.pos seen then
      some (count pc (ans.blocks c.n),Cut.freeze (jumpPc (c.ret+0)) (finish s c.p c.q c.n c.ret ans))
    else none
  else none

theorem sound {h : Mask} {d : Data} {pc : PAddr} {s : Model} {c : Call} {n : Nat} {q : Cut}
    (ok : apply h d pc s c = some (n,q)) :
    Family.advance h d (Cut.freeze pc s) n = some q := by
  dsimp only [apply] at ok
  split at ok <;> try contradiction
  rename_i start
  obtain ⟨⟨entry,ret,p,q',len⟩,width,small,lp,lq⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp start).1
  split at ok <;> try contradiction
  rename_i clear
  obtain ⟨mp,mq⟩ := Bool.and_eq_true_iff.mp clear
  have path := enter entry (run s c.p c.q c.ret width small lp lq
    (Storage.permits mp) (Storage.permits mq))
  have same : frame s c.p c.q c.n c.ret = s := by
    rw [frame,preserve ret,preserve p,preserve q',preserve len]
  rw [same] at path
  cases ok
  rw [Family.advance,Cut.thaw]
  exact congrArg (Option.map fun x => Cut.freeze x.1 x.2) path

def rule (h : Mask) (d : Data) : Segments.Rule h d where
  apply pc s := (inferCall s.regs).bind (apply h d pc s)
  sound := by
    intro pc s n q ok
    obtain ⟨c,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact sound ok

end M0.Runtime.Reloc.Family.Queries.ByteCompare
