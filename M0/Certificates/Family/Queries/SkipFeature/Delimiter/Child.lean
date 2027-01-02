import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Call
import M0.Certificates.Family.Queries.SkipFeature.Walk.Link

/-! From the child iterator's return through the actual CPU-name test.
An accepted name enters the status query with its own property slice.
A non-CPU sibling goes directly to the next child. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)

set_option maxRecDepth 65536
set_option maxHeartbeats 920000

variable {h : Mask} {d : Data} {c t : Cut}

structure Branch where
  split : Bool
  compared : Bool
  cpu : Bool
  deriving DecidableEq, Lean.ToExpr

def branch (d : Data) (j n : PAddr) (split : Bool) : Branch :=
  let k := j.toNat
  let three := n == 3
  ⟨split,three,three && d.text k == 99 && d.text (k+1) == 112 && d.text (k+2) == 117⟩

def choose (d : Data) (v : Cut) (hit : Bool) : Option Branch := do
  let .ptr j := v.model.regs.get 10 | none
  let .lit n := v.model.regs.get 11 | none
  return branch d j n hit

def Branch.ordinary (b : Branch) : Nat :=
  1 + (enterBlocks + exitBlocks b.split) + (if b.compared then 3 + (if b.cpu then 2 else 3) else 4)

def Branch.after (b : Branch) (h : Mask) (d : Data) (v : Cut) : Option Cut := do
  if b.compared then
    let w ← Family.advance h d v 3
    let (_,u) ← (ByteCompare.rule h d).apply w.pc w.model
    Family.advance h d u (if b.cpu then 2 else 3)
  else Family.advance h d v 4

private theorem Branch.follow {b : Branch} (ok : b.after h d c = some t) :
    ∃ n, Family.advance h d c n = some t := by
  unfold Branch.after at ok
  split at ok
  · obtain ⟨w,head,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨n,u⟩,read,last⟩ := Option.bind_eq_some_iff.mp ok
    have mid : Family.advance h d w n = some u := by
      have part := (ByteCompare.rule h d).sound read
      rwa [Family.advance,Cut.thaw] at part
    refine ⟨3+n+(if b.cpu then 2 else 3),?_⟩
    rw [advance_split,advance_split,head,Option.bind_some,mid,Option.bind_some]
    exact last
  exact ⟨4,ok⟩

/-- The property iterator passed to usableHarts begins immediately
after the padded child name, at the two live values from Walk. -/
def Branch.post (b : Branch) (c t : Cut) : Prop :=
  if b.cpu then
    let obj := (t.model.regs.get 10).literal.getD 0
    t.pc = KA.usableHarts ∧ t.model.regs.get 10 = .lit obj ∧
    Iterator.word t.cells (obj+72) (.lit KA.deviceTree) ∧
    Iterator.word t.cells (obj+80) (c.model.regs.get 21) ∧
    Iterator.word t.cells (obj+88) (c.model.regs.get 25)
  else t.pc = Walk.start

instance (b : Branch) (c t : Cut) : Decidable (b.post c t) := by
  unfold Branch.post Iterator.word
  infer_instance

def classifyWith (h : Mask) (d : Data) (call : Cut → Option (Call × Bool × Cut)) (c : Cut) : Option (Branch × Cut) := do
  guard (c.pc = Walk.resume)
  let u ← Family.advance h d c 1
  let (a,hit,v) ← call u
  guard (a.key = 64 ∧ c.model.regs.get 18 = .ptr (addr a.pos) ∧
    c.model.regs.get 19 = .lit (addr a.width))
  let b ← choose d v hit
  let t ← b.after h d v
  if b.post c t then return (b,t)
  else none

/-- The scalar loop and aligned memchr return the same component to
the CPU test. Each supplies its own proof of the intervening path. -/
theorem classifiedWith {b : Branch} {call : Cut → Option (Call × Bool × Cut)}
    {path : Cut → Cut → Prop}
    (run : ∀ {u v a hit}, call u = some (a,hit,v) →
      ∃ q, First a.key d.text a.pos a.width q ∧ hit = matched q ∧
        a.post d u v hit (length a.width q) ∧ path u v)
    (join : ∀ {u v k}, Family.advance h d c 1 = some u → path u v →
      Family.advance h d v k = some t → path c t)
    (ok : classifyWith h d call c = some (b,t)) :
    (∃ j size q, c.model.regs.get 18 = .ptr (addr j) ∧ c.model.regs.get 19 = .lit (addr size) ∧
      First 64 d.text j size q ∧ b = branch d (addr j) (addr (length size q)) (matched q)) ∧
    b.post c t ∧ path c t := by
  unfold classifyWith at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,hit,v⟩,part,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only [guard] at ok
  split at ok <;> try contradiction
  rename_i source
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b',label,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i done
  cases ok
  obtain ⟨q,first,rfl,post,body⟩ := run part
  rw [source.1] at first
  refine ⟨⟨a.pos,a.width,q,source.2.1,source.2.2,first,?_⟩,done,?_⟩
  · unfold choose at label
    rw [post.2.1,post.2.2.1] at label
    exact (Option.some.inj label).symm
  obtain ⟨k,path⟩ := Branch.follow tail
  exact join head body path

def classify (h : Mask) (d : Data) := classifyWith h d (invoke h d)

theorem classified {b : Branch} (ok : classify h d c = some (b,t)) :
    (∃ j size q, c.model.regs.get 18 = .ptr (addr j) ∧ c.model.regs.get 19 = .lit (addr size) ∧
      First 64 d.text j size q ∧ b = branch d (addr j) (addr (length size q)) (matched q)) ∧
    b.post c t ∧ ∃ n, Family.advance h d c n = some t := by
  refine classifiedWith (path := fun u v => ∃ n, Family.advance h d u n = some v) ?_ ?_ ok
  · intro u v a hit part
    obtain ⟨q,_,first,eq,post,body⟩ := invoked part
    exact ⟨q,first,eq,post,_,body⟩
  intro u v k head mid tail
  obtain ⟨n,body⟩ := mid
  refine ⟨1+n+k,?_⟩
  rw [advance_split,advance_split,head,Option.bind_some,body,Option.bind_some]
  exact tail

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
