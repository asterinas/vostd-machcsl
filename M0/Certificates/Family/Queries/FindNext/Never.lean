import M0.Certificates.Family.Queries.FindNext.Guard

/-! No complete argument certificate can precede or follow an observed parser diagnostic. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance neverWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

namespace Lower

private theorem splitRun {pc : PAddr} {d : Data} {n r : Nat} :
    Reloc.run program d pc s (n+r) =
      (Reloc.run program d pc s n).bind fun q => Reloc.run program d q.1 q.2 r := by
  induction n generalizing pc s with
  | zero => simp [Reloc.run]
  | succ n ih =>
    rw [Nat.succ_add,Reloc.run,Reloc.run,Option.bind_assoc]
    simp only [ih]

/-- Even a shorter successful trace is impossible. Every search prefix
still lacks the required upper-frame initrd slot, and at the diagnostic
PC there is no further edge in the linked replay table. -/
theorem rejects {n : Nat}
    (pre : Cut.advance (searchData img dt) (Reloc.Args.start dt) n = some t)
    (stuck : program.lookup t.pc = none) (m : Nat) :
    ¬ Reloc.Args.Verified img dt m := by
  rintro ⟨q,ok,final⟩
  have path := Cut.correct pre
  have success := Cut.correct ok
  by_cases before : m ≤ n
  · rw [← Nat.add_sub_of_le before,splitRun] at path
    obtain ⟨⟨pc,u⟩,early,_⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨normal,small⟩ := run initial early
    rw [success] at normal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj normal)
    have slot : lookup (0xc000+0x3ef0) 8 q.model.cells = some (.lit 0) := final.2.2.2.2.2.2.2.2
    exact (by decide : ¬ 0xc000+0x3ef0 < 0xce70) ((small _ (member slot)).resolve_right (List.not_mem_nil))
  have beyond : n+1 ≤ m := by omega
  rw [← Nat.add_sub_of_le beyond,Nat.add_assoc,splitRun,(run initial path).1,Option.bind_some] at success
  rw [Nat.add_comm 1,Reloc.run] at success
  simp only [Reloc.step,stuck,bind,Option.bind] at success
  contradiction

end Lower

end M0.Runtime.Reloc.Family.Queries.FindNext
