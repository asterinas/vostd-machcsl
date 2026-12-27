import M0.Runtime.Reloc.Family.Processors

/-! Frame the four live extension-mask words through code that may not
write them. At CPU boundaries the only two possibilities are the initial
pair and the intersection with the extensions of an enabled CPU. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

def words (seen : Bool) : Cells :=
  let lo := Value.lit (if seen then 0x27e5c80011ad else 0xfffffffffc2111ad)
  let hi := Value.lit (if seen then 0x20250090 else 0x3ffffffffff)
  [⟨0x3cd8,8,lo⟩,⟨0x3ce0,8,hi⟩,⟨0x3cf0,8,lo⟩,⟨0x3cf8,8,hi⟩]

def invariant (c : Cut) (seen : Bool) : Cut := { c with cells := words seen ++ c.cells }

def framed (img : Image) (dt : File) : Data :=
  { data img dt with writable := fun k => k < 0x3ee8 && (k < 0x3cd8 || 0x3d00 ≤ k) }

variable {img : Image} {dt src : File} {c q t : Cut} {n : Nat} {h : Mask}

theorem framedCompatible (a : Agreement h src dt) (img : Image) :
    Compatible h (framed img src) (framed img dt) :=
  ⟨a.size,rfl,rfl,a.enter_eq,a.octet⟩

theorem preserve (run : Path (framed img dt) c q n) (seen : Bool) :
    Path (data img dt) (invariant c seen) (invariant q seen) n := by
  intro e bank m st acc mem
  have guard : Access e (framed img dt) bank m := ⟨acc.extra,acc.inside,acc.text,acc.ro⟩
  obtain ⟨u,path,post,allowed⟩ := run guard
    (fun x hx => mem x (List.mem_append_right _ hx))
  refine ⟨u,path,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hw | hq
    · have prior := mem x (List.mem_append_left _ hw)
      apply Eq.trans _ prior
      apply Allocation.read_ext
      intro j hj
      apply allowed
      have bounds : 0x3cd8 ≤ x.pos ∧ x.pos + x.width ≤ 0x3d00 := by
        simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl <;> simp
      simp only [framed,Bool.and_eq_false_imp,decide_eq_true_eq,Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    exact post x hq
  · intro j hj
    apply allowed
    change decide (j < 0x3ee8) = false at hj
    simp only [framed,hj,Bool.false_and]

/-- The target may retain a subset of the stack facts. Registers and
the next PC must agree exactly. -/
def covers (a b : Cut) : Bool :=
  a.pc == b.pc && decide (a.regs = b.regs) &&
    b.cells.all fun x => decide (lookup x.pos x.width a.cells = some x.value)

theorem project {d : Data} (ok : covers c t = true) : Path d c t 0 := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hp,hr⟩,keep⟩ := ok
  intro e bank m st acc mem
  refine ⟨st,?_,fun x hx => mem.lookup (keep x hx),Allows.refl d st⟩
  simp only [Replay.Program.run,Model.state,Cut.model,hp,hr]

abbrev Pieces := List (Nat × Cut)

def length (xs : Pieces) := (xs.map Prod.fst).sum

theorem part {post : Cut → Prop} {xs : Pieces} {d e : Data}
    (a : Compatible h d e) (check : checked h d post c xs) :
    ∃ t, Path e c t (length xs) ∧ post t := by
  obtain ⟨q,step,last⟩ := a.assemble (n := length xs) ⟨xs,rfl,check⟩
  exact ⟨q,Path.ofAdvance step,last⟩

theorem join {xs : Pieces} (a : Agreement h src dt) (seen : Bool)
    (check : checked h (framed img src) (fun q => covers q t = true) c xs) :
    Path (data img dt) (invariant c seen) (invariant t seen) (length xs) := by
  obtain ⟨u,path,last⟩ := part (framedCompatible a img) check
  exact preserve (path.trans (project last)) seen

end M0.Runtime.Reloc.Feature
