import M0.Certificates.Family.Queries.SkipFeature.Walk.Proof
import M0.Certificates.Family.Queries.SkipFeature.Walk.Decode

/-! Instantiate only the registers live at the continuation. Keep every
plain caller cell outside the three writable areas, including the ISA
masks and the inlined iterator's byte flag. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells}
  {j limit stop len n k : Nat} {key : Fdt.Name}

variable {c : Cut} {visit : Visit}

def Visit.pc : Visit → PAddr
  | .finished => Feature.stop
  | .child .. => resume

def Visit.words (f : Frame) (limit : Nat) : Visit → Cells
  | .finished => []
  | .child _ stop _ =>
    [⟨offset (f.cur+0),8,.ptr (addr (stop+4))⟩,
     ⟨offset (f.cur+8),8,.lit (addr (limit-stop-4))⟩]

def Visit.regs (f : Frame) (limit : Nat) : Visit → Regs
  | .finished => fun i => if i = 2 then .lit f.sp else .reg i
  | .child j _ n => fun i =>
    let left := limit-(j+4)
    if i = 1 then .lit resume else
    if i = 2 then .lit f.sp else
    if i = 8 then .lit f.cur else
    if i = 9 then .lit 1 else
    if i = 18 then .ptr (addr (j+4)) else
    if i = 19 then .lit (addr n) else
    if i = 20 then .lit KA.deviceTree else
    if i = 21 then .ptr (addr (j+4+Fdt.align4 (n+1))) else
    if i = 22 then .lit (addr (left+4)) else
    if i = 23 then .lit f.size else
    if i = 24 then .ptr (addr j) else
    if i = 25 then .lit (addr (left-Fdt.align4 (n+1))) else
    if i = 26 then .ptr f.parent else
    if i = 27 then .lit 4 else .reg i

def Visit.cut (v : Visit) (f : Frame) (limit : Nat) (c : Cut) : Cut :=
  Cut.freeze v.pc ⟨v.regs f limit,v.words f limit ++ c.cells.filter f.keep⟩

def Visit.Post (f : Frame) (limit : Nat) (t : Model) : Visit → Prop
  | .finished => t.regs.get 2 = .lit f.sp
  | .child j stop n => Returned f t j limit stop n

private theorem registers (post : Visit.Post f limit t visit) :
    Substitution.regs t.regs (visit.regs f limit) = t.regs := by
  funext i
  cases visit with
  | finished =>
    by_cases eq : i = 2
    · subst i; exact (show t.regs.get 2 = .lit f.sp from post).symm
    simp only [Substitution.regs,Visit.regs,ite_eq_right eq]
    rfl
  | child j stop n =>
    obtain ⟨u,call,result⟩ := post
    have stack : t.regs.get 2 = .lit f.sp := by
      have p := result.out.stack
      rw [SkipReturn.lower_add] at p
      exact p
    have cases' : ∀ k : Reg,
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by decide +kernel
    rcases cases' i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    · exact (result.out.ra).symm
    · exact (stack).symm
    · exact (result.out.s0.trans call.cursor).symm
    · exact (result.out.s1.trans call.beginTag).symm
    · exact (result.out.s2.trans call.text).symm
    · exact (result.out.s3.trans call.count).symm
    · exact (result.high.s4.trans call.tree).symm
    · exact (result.high.s5.trans call.dataPtr).symm
    · exact (result.high.s6.trans call.whole).symm
    · exact (result.high.s7.trans call.length).symm
    · exact (result.high.s8.trans call.orig).symm
    · exact (result.high.s9.trans call.dataLen).symm
    · exact (result.high.s10.trans call.parent).symm
    · exact (result.high.s11.trans call.nop).symm

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.cells from M0.Certificates.Family.Queries.SkipFeature.Registers

private theorem stable (f : Frame) (cs : Cells) (r : Regs) :
    (cs.filter f.keep).map (Substitution.cell r) = cs.filter f.keep := by
  have filters : cs.filter f.keep = (cs.filter f.name.stable).filter f.stream.stable := by
    rw [List.filter_filter];rfl
  rw [filters]
  exact M0.Runtime.Reloc.Family.Queries.SkipFeature.cells _ _

theorem view (post : Visit.Post f limit t visit) :
    Substitution.cut t.regs (visit.cut f limit c) =
      Cut.freeze visit.pc ⟨t.regs,visit.words f limit ++ c.cells.filter f.keep⟩ := by
  have fixed : (visit.words f limit).map (Substitution.cell t.regs) = visit.words f limit := by
    cases visit <;> rfl
  rw [Substitution.cut,Visit.cut,Cut.thaw]
  simp only [Substitution.model,List.map_append,stable,registers post,fixed]
  rfl

theorem known (post : Visit.Post f limit t visit) :
    ∀ x ∈ visit.words f limit, Reloc.lookup x.pos x.width t.cells = some x.value := by
  intro x hx
  cases visit with
  | finished => cases hx
  | child j stop n =>
    obtain ⟨_,_,result⟩ := post
    simp only [Visit.words,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact result.out.ptr.known
    exact result.out.left.known

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
