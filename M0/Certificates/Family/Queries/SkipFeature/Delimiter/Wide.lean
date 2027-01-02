import M0.Certificates.Family.Queries.SkipFeature.Batch
import M0.Certificates.Family.Queries.FindNext.Ordinary.Spelling

/-! First component of a long child name. The linked implementation
calls memchr_aligned. Parse the head and final scalar loops with the
ordinary byte scanner. The 31-byte stem bound suffices for the
first '@' in a node name even when its unit address is much longer.
It leaves at most two pairs of words to examine before the byte loop. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter.Wide
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped ByteScan

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {img : Image} {src : File} {c t : Cut} {hit : Bool}

private theorem first_eq {q : ByteScan.Result} {data : Bytes} {i n : Nat} {key : PAddr}
    (first : First key data i n q) :
    q = search data (Loop.split key).test i n := by
  induction first with
  | found hit => simp [search,hit]
  | last miss => simp [search,miss]
  | skip miss tail ih =>
    simp [search,miss,ih,Nat.ne_of_gt tail.nonempty]

/-- Both scalar and aligned searches return the component used by
the grammar. The 31-byte check only limits the stem, irrespective
of how many unit-address bytes follow it. -/
theorem stem {q : ByteScan.Result} {d : Data} {i n : Nat} {name : Fdt.Name}
    (srcBytes : d.text = Dtb.byte src) (read : Fdt.cstr src (i+4) n = some name)
    (valid : Fdt.Format.nodeName name = true)
    (first : First 64 d.text (i+4) name.length q) :
    length name.length q = (name.takeWhile (· != 64)).length ∧
      length name.length q ≤ 31 := by
  have same : length name.length q = (name.takeWhile (· != 64)).length := by
    rw [← FindNext.Ordinary.segment_eq srcBytes read]
    unfold FindNext.Ordinary.segment FindNext.Ordinary.marker
    rw [← first_eq first]
    cases q <;> rfl
  simp only [Fdt.Format.nodeName,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨same,by rw [same]; exact valid.1.1.2⟩

/-- A DTB name starts on a 4-byte boundary. With a four-byte head,
memchr consults the byte scanner before probing the aligned words.
A full pair without any match advances over both words. A candidate
pair is searched from its beginning, with a scalar final loop. -/
def parts (a : Call) (q : ByteScan.Result) : List Op :=
  let stem := length a.width q
  let head := (8 - a.pos % 8) % 8
  if stem < head then [.blocks 9,.bytes,.blocks 11]
  else
    let introPath : List Op := if head = 0 then [.blocks 7] else [.blocks 9,.bytes,.blocks 1]
    let pairs := (stem-head)/16
    let left := a.width-head-16*pairs
    let probes := 2*pairs + if 16 ≤ left then 1 else 0
    if left = 0 then introPath ++ [.blocks (probes+6)]
    else introPath ++ [.blocks (probes+2),.bytes,.blocks (if matched q then 11 else 5)]

def eligible (a : Call) (d : Data) (c : Cut) : Prop :=
  c.pc = KA.isaNext ∧ a.pos % 4 = 0 ∧ 16 ≤ a.width ∧ a.pos+a.width ≤ d.size ∧ d.size < 2^32

instance (a : Call) (d : Data) (c : Cut) : Decidable (eligible a d c) := by
  unfold eligible
  infer_instance

def invoke (img : Image) (src : File) (c : Cut) : Option (Call × Bool × Cut) := do
  let d := Feature.data img src
  let a ← arguments d c
  guard (eligible a d c)
  let q := search d.text (Loop.split a.key).test a.pos a.width
  guard (length a.width q ≤ 31 ∧ (probeMask src).outside a.pos (q.bytes a.width))
  let t ← batch img src c (parts a q)
  if a.post d c t (matched q) (length a.width q) then return (a,matched q,t)
  else none

theorem invoked {a : Call} (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : invoke img src c = some (a,hit,t)) :
    let d := Feature.data img src
    ∃ q, arguments d c = some a ∧ eligible a d c ∧ First a.key d.text a.pos a.width q ∧
      length a.width q ≤ 31 ∧ hit = matched q ∧ a.post d c t hit (length a.width q) ∧
      ∃ n, SkipFeature.Segment img src c t n := by
  dsimp only [invoke] at ok
  obtain ⟨x,args,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only [guard] at ok
  split at ok <;> try contradiction
  rename_i room
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i bound
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,path,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i post
  cases ok
  exact ⟨_,args,room,First.seen _ _ _ (Nat.lt_of_lt_of_le (by decide) room.2.2.1),
    bound.1,rfl,post,sequence_sound (step := Op.next img src) (Op.sound ro) path⟩

open SkipTail (addr)

def classify (img : Image) (src : File) :=
  classifyWith (probeMask src) (Feature.data img src) (invoke img src)

theorem classified {b : Branch} (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : classify img src c = some (b,t)) :
    (∃ j size q, c.model.regs.get 18 = .ptr (addr j) ∧ c.model.regs.get 19 = .lit (addr size) ∧
      First 64 (Feature.data img src).text j size q ∧ b = branch (Feature.data img src) (addr j) (addr (length size q)) (matched q)) ∧
    b.post c t ∧ ∃ n, SkipFeature.Segment img src c t n := by
  refine classifiedWith (path := fun u v => ∃ n, SkipFeature.Segment img src u v n) ?_ ?_ ok
  · intro u v a hit part
    obtain ⟨q,_,_,first,_,eq,post,body⟩ := invoked ro part
    exact ⟨q,first,eq,post,body⟩
  intro u v k head mid tail
  obtain ⟨n,body⟩ := mid
  exact ⟨_,Segment.trans (Segment.trans (Segment.advance head) body) (Segment.advance tail)⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter.Wide
