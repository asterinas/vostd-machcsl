import M0.Certificates.Family.Processors

/-! Frame the four live extension-mask words through code that may not
write them. The ordinary QEMU template needs only the initial and
reference pairs. The same frame rule also preserves any other pair. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

def Masks.initial : Masks := ⟨0xfffffffffc2111ad,0x3ffffffffff⟩

def Masks.meet (cpu incoming : Masks) : Masks :=
  ⟨cpu.low &&& incoming.low,cpu.high &&& incoming.high⟩

def Masks.cells (ms : Masks) : Cells :=
  [⟨0x3cd8,8,.lit ms.low⟩,⟨0x3ce0,8,.lit ms.high⟩,
    ⟨0x3cf0,8,.lit ms.low⟩,⟨0x3cf8,8,.lit ms.high⟩]

def Masks.seen (b : Bool) : Masks := if b then .reference else .initial

def masked (c : Cut) (ms : Masks) : Cut := { c with cells := ms.cells ++ c.cells }

def invariant (c : Cut) (seen : Bool) : Cut := masked c (.seen seen)

def framed (img : Image) (dt : File) : Data :=
  { data img dt with writable := fun k => k < 0x3ee8 && (k < 0x3cd8 || 0x3d00 ≤ k) }

variable {img : Image} {dt src : File} {c q t : Cut} {n : Nat} {h : Mask}

theorem framedCompatible (a : Agreement h src dt) (img : Image) :
    Compatible h (framed img src) (framed img dt) :=
  ⟨a.size,rfl,rfl,a.feature_eq,a.octet⟩

private theorem retain (run : Path (framed img dt) c q n) (ys : Cells)
    (inside : ∀ x ∈ ys, 0x3cd8 ≤ x.pos ∧ x.pos + x.width ≤ 0x3d00) :
    Path (data img dt) { c with cells := ys ++ c.cells } { q with cells := ys ++ q.cells } n := by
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
      have bounds := inside x hw
      simp only [framed,Bool.and_eq_false_imp,decide_eq_true_eq,Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    exact post x hq
  · intro j hj
    apply allowed
    change decide (j < 0x3ee8) = false at hj
    simp only [framed,hj,Bool.false_and]

theorem unframe (run : Path (framed img dt) c q n) : Path (data img dt) c q n :=
  retain run [] (by simp)

theorem preserveMasks (run : Path (framed img dt) c q n) (ms : Masks) :
    Path (data img dt) (masked c ms) (masked q ms) n := by
  refine retain run ms.cells ?_
  intro x hx
  simp only [Masks.cells,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

theorem preserve (run : Path (framed img dt) c q n) (seen : Bool) :
    Path (data img dt) (invariant c seen) (invariant q seen) n :=
  preserveMasks run (.seen seen)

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
