import M0.DeviceTree.Format.Check

/-! Report the offsets of tokens with nonzero intra-token fill. File
offsets refer to the original token words, including the leading NOPs.
Reject malformed inputs before reporting any fill diagnostics. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

variable {dt : File} {doc : Document} {ts : List Token} {j : Nat} {js : List Nat}

def fillIssues (dt : File) : Option (List Nat) :=
  (decode dt .opaque).map fun doc =>
    (doc.tokens.filter fun t => !t.zeroFill dt).map Token.pos

theorem fillIssues_checked : (fillIssues dt).isSome = check dt .opaque := by
  simp [fillIssues,check]

private theorem all_zero :
    (ts.filter fun t => !t.zeroFill dt).map Token.pos = [] ↔
      ts.all (Token.zeroFill dt) = true := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases eq : t.zeroFill dt <;> simp [eq,ih] at *

theorem fillIssues_clean : fillIssues dt = some [] ↔ check dt = true := by
  constructor
  · intro ok
    obtain ⟨d,decoded,eq⟩ := Option.map_eq_some_iff.mp ok
    have valid := decode_iff.mp decoded
    exact check_iff.mpr ⟨d,{valid with padding := all_zero.mp eq}⟩
  intro ok
  obtain ⟨d,valid⟩ := check_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨d,decode_iff.mpr valid.relax,all_zero.mpr valid.padding⟩

theorem fillIssues_position (h : fillIssues dt = some js) :
    j ∈ js ↔ ∃ d t, Valid dt d .opaque ∧ t ∈ d.tokens ∧ t.pos = j ∧ t.zeroFill dt = false := by
  obtain ⟨d,decoded,rfl⟩ := Option.map_eq_some_iff.mp h
  have valid := decode_iff.mp decoded
  constructor
  · intro mem
    obtain ⟨t,has,rfl⟩ := List.mem_map.mp mem
    obtain ⟨here,bad⟩ := List.mem_filter.mp has
    exact ⟨d,t,valid,here,rfl,by simpa using bad⟩
  rintro ⟨other,t,ok,here,rfl,bad⟩
  cases valid.unique ok
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨here,by simp [bad]⟩,rfl⟩

end M0.Runtime.Fdt.Format
