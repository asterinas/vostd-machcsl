import M0.Runtime.Tail

/-! Extend the replay dispatcher at a fresh program counter. Successful
prefixes keep their exact states and block counts. Only the additional
instruction rows need new ELF and memory layout checks. -/
namespace M0.Runtime
open MachCSL M0.Mapped

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

namespace Replay.Program

def insert (x : Piece) : Program → Program
  | .leaf old =>
    if x.pc < old.pc then .fork old.pc (.leaf x) (.leaf old)
    else .fork x.pc (.leaf old) (.leaf x)
  | .fork pivot l r =>
    if x.pc < pivot then .fork pivot (insert x l) r else .fork pivot l (insert x r)

theorem lookup_insert (x : Piece) (p : Program) (pc : PAddr) :
    (p.insert x).lookup pc = if pc = x.pc then some x else p.lookup pc := by
  induction p with
  | leaf old =>
    simp only [insert]
    split <;> simp only [lookup] <;> (repeat' split) <;> first | rfl | grind
  | fork pivot l r left right =>
    simp only [insert]
    split <;> simp only [lookup,left,right] <;> (repeat' split) <;> first | rfl | grind

theorem step_insert (p : Program) (x : Piece) (bank : RamBank) (s : Early.State) :
    (p.insert x).step bank x.pc s = x.run bank s := by
  rw [step,lookup_insert,ite_eq_left rfl]
  rfl

theorem rows_insert (x : Piece) (p : Program) :
    (p.insert x).rows ⊆ p.rows ++ x.rows := by
  induction p with
  | leaf old =>
    intro a h
    simp only [insert] at h
    split at h <;> simp only [rows,List.mem_append] at h ⊢ <;> grind
  | fork pivot l r left right =>
    intro a h
    simp only [insert] at h
    split at h <;> simp only [rows,List.mem_append] at h ⊢
    · exact h.elim (fun hl => (List.mem_append.mp (left hl)).imp_left Or.inl) (fun hr => .inl (.inr hr))
    exact h.elim (fun hl => .inl (.inl hl)) (fun hr => (List.mem_append.mp (right hr)).imp_left Or.inr)

theorem run_insert {x : Piece} {p : Program} {bank : RamBank} {pc dest : PAddr}
    {s t : Early.State} {n : Nat} (fresh : p.lookup x.pc = none)
    (runOK : p.run bank pc s n = some (dest,t)) :
    (p.insert x).run bank pc s n = some (dest,t) := by
  induction n generalizing pc s with
  | zero => exact runOK
  | succ n ih =>
    rw [run,step] at runOK ⊢
    have ne : pc ≠ x.pc := by
      intro eq
      rw [eq,fresh] at runOK
      contradiction
    rw [lookup_insert,ite_eq_right ne]
    obtain ⟨⟨q,u⟩,hit,nextRun⟩ := Option.bind_eq_some_iff.mp runOK
    exact Option.bind_eq_some_iff.mpr ⟨(q,u),hit,ih nextRun⟩

end Replay.Program

structure ExtraCode [Board] (img : Image) (rows : Switch.Code) : Prop where
  instructions : codeOK img rows = true
  layout : img.codeLayout rows = true
  available : Input.fresh rows = true
  below : (pcs rows).all (fun a => decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true
  covered : (pcs rows).all (fun a => decide (kernelWindow.contains a 4)) = true

theorem ProgramCode.insert [Board] {img : Image} {p : Replay.Program} {x : Replay.Piece}
    (prev : ProgramCode img p) (extra : ExtraCode img x.rows) :
    ProgramCode img (p.insert x) := by
  have sub := Replay.Program.rows_insert x p
  have keep (pred : PAddr → Bool) (a : (pcs p.rows).all pred = true)
      (b : (pcs x.rows).all pred = true) :
      (pcs (p.insert x).rows).all pred = true := by
    rw [List.all_eq_true]
    intro pc mem
    obtain ⟨row,found,rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp (sub found) with h | h
    · exact List.all_eq_true.mp a _ (List.mem_map_of_mem h)
    exact List.all_eq_true.mp b _ (List.mem_map_of_mem h)
  refine ⟨prev.toFindCode,Early.codeOK_subset img ?_ sub,keep _ prev.layoutTail extra.layout,
    keep _ prev.available extra.available,keep _ prev.below extra.below,keep _ prev.covered extra.covered⟩
  rw [codeOK_append,prev.instructions,extra.instructions]

end M0.Runtime
