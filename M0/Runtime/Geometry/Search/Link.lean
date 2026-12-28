import M0.Runtime.Geometry.Search.Model

/-! Discharge the selection model for the three boot records. The
existing instruction schedule is checked against the computed trace. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def data (l : RegionLayout) (dst : Bytes) : Bytes :=
  let ram := span l.ram.base l.ram.limit 8
  let image := span l.kernelStart l.kernelEnd 4
  let blob := span l.dtbStart l.dtbEnd 5
  blob.put (image.put (ram.put dst 0) 24) 48

namespace BootSweep
open Search

inductive Pass where
  | low | first | image | middle | blob | last

namespace Pass

def begin (l : RegionLayout) : Pass → Nat
  | .low => 0 | .first => l.ram.base | .image => l.kernelStart
  | .middle => l.kernelEnd | .blob => l.dtbStart | .last => l.dtbEnd

def finish (l : RegionLayout) : Pass → Nat
  | .low => l.ram.base | .first => l.kernelStart | .image => l.kernelEnd
  | .middle => l.dtbStart | .blob => l.dtbEnd | .last => l.ram.limit

def tag : Pass → Addr
  | .low => 1 | .image => 4 | .blob => 5 | _ => 8

/-- Slice the single checked boot schedule at each search boundary.
The two following blocks are emitted by the generic writer. -/
def program (p : Pass) :=
  let (start,n) := match p with
    | .low => (3,18) | .first => (23,24) | .image => (49,24)
    | .middle => (75,24) | .blob => (101,24) | .last => (127,22)
  replay Merge.all ((Merge.indices.drop start).take n)

end Pass

def input (l : RegionLayout) :=
  [span l.ram.base l.ram.limit 8,span l.kernelStart l.kernelEnd 4,span l.dtbStart l.dtbEnd 5]

theorem table (l : RegionLayout) (dst : Bytes) : Rows (data l dst) 0 (input l) := by
  refine ⟨⟨Eq.trans ?_ (pack_eq _),Eq.trans ?_ (pack_eq _),?_⟩,
    ⟨Eq.trans ?_ (pack_eq _),Eq.trans ?_ (pack_eq _),?_⟩,
    ⟨Eq.trans ?_ (pack_eq _),Eq.trans ?_ (pack_eq _),?_⟩,trivial⟩
  all_goals kernel_rfl

private theorem stop_eq {a z : Nat} (h : a < z) : word a + word (z-a) = word z := by
  rw [BitVec.add_comm,word,word,word, ← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.le_of_lt h)]

private theorem ult_eq {a z : Nat} (h : a < z) (top : z < 2^64) : (word a).ult (word z) = true := by
  rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h top), Nat.mod_eq_of_lt top]
  exact h

private theorem ge_eq {a z : Nat} (h : z ≤ a) (top : a < 2^64) : (word a).ult (word z) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt top,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h top)]
  omega

theorem shape {l : RegionLayout} (v : l.Valid) (p : Pass) :
    (input l).any (future (word (p.begin l))) = true ∧
      discover (input l) (p.begin l) = ⟨p.begin l,p.finish l,p.tag,p.program⟩ := by
  have a := v.low
  have b := v.before
  have c := v.kernel
  have d := v.gap
  have e := v.blob
  have f := v.after
  have g := v.top
  have g' := v.topPage
  have hi : (word l.ram.limit).ult (BitVec.allOnes 64) = true := by
    rw [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g]
    change l.ram.limit < 0xffffffffffffffff
    omega
  have aa := stop_eq (show l.ram.base < l.ram.limit by omega)
  have endWord (n : Nat) (hn : n < 2^64) : (word n).toNat = n := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  have ofNatWord (n : Nat) : BitVec.ofNat 64 n = word n := rfl
  cases p
  all_goals
    simp (disch := omega) only [Pass.begin,Pass.finish,input,span,ofNatWord,discover,tagResult,tagCode,
      boundCode,tagTrace,boundTrace,boundResult,probeTag,probeBound,selectBound,
      Fold.trace,List.any_cons,List.any_nil,List.isEmpty_cons,List.foldl_cons,List.foldl_nil,
      tagFold,boundFold,future,covers,score,keepTag,endpoint,past,
      aa,stop_eq c,stop_eq e,ult_eq,ge_eq,hi,
      Bool.false_and,Bool.true_and,Bool.true_or,Bool.false_or,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,endWord,true_and]
    first | kernel_rfl | constructor

end BootSweep

open BootSweep

def intervals (l : RegionLayout) : List Search.Interval :=
  [.low,.first,.image,.middle,.blob,.last].map fun (p : Pass) =>
    ⟨p.begin l,p.finish l,p.tag,p.program⟩

def passes : List Site :=
  [.low,.first,.image,.middle,.blob,.last].flatMap fun (p : Pass) => p.program ++ push

theorem bootSweep {l : RegionLayout} (v : l.Valid) (dst : Bytes) :
    Search.Sweep 3 (data l dst) l.ram.limit 0 (intervals l) := by
  have one (p : Pass) : Search.Interval.valid ⟨p.begin l,p.finish l,p.tag,p.program⟩ 3 (data l dst) := by
    obtain ⟨has,eq⟩ := shape v p
    rw [← eq]
    exact Search.discover_valid (table l dst) (by change 3 ≤ 512; decide) has
  have a := v.before
  have b := v.kernel
  have c := v.gap
  have d := v.blob
  have e := v.after
  refine .more (one .low) v.low ?_ (.more (one .first) a ?_ (.more (one .image) b ?_
    (.more (one .middle) c ?_ (.more (one .blob) d e (.last (one .last) e rfl)))))
  all_goals dsimp only [Pass.finish]; omega

end M0.Runtime.Geometry.Normalize
