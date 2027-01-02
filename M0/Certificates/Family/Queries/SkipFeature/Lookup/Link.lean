import M0.Certificates.Family.Queries.SkipFeature.Lookup.Decode
import M0.Certificates.Family.Queries.SkipFeature.Lookup.Proof

/-! Infer the live search from Cpu::property's own stack and registers.
Only the two payload words and matched name pointer are needed by the
success epilogue. Both branches reload the caller's saved registers. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value
  M0.Runtime.Reloc.Family.Queries.SkipFeature.cells from M0.Certificates.Family.Queries.SkipFeature.Registers

variable {c : Cut}

def held (i : Reg) := preserved i && i != 1 && i != 19

def words (f : Frame) (dt : File) : Option Nat → Cells
  | none => []
  | some j =>
    [⟨offset (f.out+16),8,.ptr (addr (j+12))⟩,
     ⟨offset (f.out+24),8,.lit (addr (SkipProperty.size dt j))⟩]

def resumeRegs (r : Regs) (dt : File) (q : Option Nat) : Regs := fun i =>
  if held i then r i else if i = 19 then
    match q with
    | some j => .ptr (addr (SkipProperty.start dt j))
    | none => .reg i
  else .reg i

def exit (f : Frame) (c : Cut) (dt : File) (q : Option Nat) :=
  Cut.freeze (resultPC q) ⟨resumeRegs c.model.regs dt q,
    words f dt q ++ c.cells.filter f.region.stable⟩

private theorem Live.same (start : Live f s) (out : Live f t) {i : Reg} (ok : held i = true) :
    t.regs i = s.regs i := by
  have group : ∀ k : Reg, held k = true → k = 2 ∨ k = 8 ∨ k = 9 ∨ k = 18 ∨
      (20 ≤ k.toNat ∧ k.toNat ≤ 27) := by decide +kernel
  rcases group i ok with rfl|rfl|rfl|rfl|⟨lo,hi⟩
  · exact out.stack.trans start.stack.symm
  · exact out.dst.trans start.dst.symm
  · exact out.width.trans start.width.symm
  · exact out.path.trans start.path.symm
  have nz : i ≠ 0#5 := by rintro rfl; contradiction
  have same := (out.high.preserved lo hi).trans (start.high.preserved lo hi).symm
  simpa only [Regs.get,ite_eq_right nz] using same

private theorem Result.view (start : Live f c.model) (out : Result f t dt q)
    (plainRegs : ∀ i : Reg, held i = true → plain (c.model.regs i) = true) :
    Substitution.cut t.regs (exit f c dt q) =
      Cut.freeze (resultPC q) ⟨t.regs,words f dt q ++ c.cells.filter f.region.stable⟩ := by
  have regs : Substitution.regs t.regs (resumeRegs c.model.regs dt q) = t.regs := by
    funext i
    simp only [resumeRegs,Substitution.regs]
    split
    · rename_i keep
      exact (M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value (plainRegs i keep) t.regs).trans (start.same out.1 keep).symm
    split
    · rename_i same
      subst i
      cases q with
      | none => rfl
      | some j => exact (out.2 j rfl).name.symm
    rfl
  have fixed : (words f dt q).map (Substitution.cell t.regs) = words f dt q := by
    cases q <;> rfl
  rw [Substitution.cut,exit,Cut.thaw]
  simp only [Substitution.model,List.map_append,M0.Runtime.Reloc.Family.Queries.SkipFeature.cells,
    regs,fixed]
  rfl

private theorem Result.known (out : Result f t dt q) :
    ∀ x ∈ words f dt q, Reloc.lookup x.pos x.width t.cells = some x.value := by
  intro x hx
  cases q with
  | none => cases hx
  | some j =>
    have field := out.2 j rfl
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact field.value.known
    exact field.size.known

structure Args where
  top : Nat
  key : PAddr
  width : PAddr
  pos : Nat
  limit : Nat

def Args.frame (a : Args) (c : Cut) : Frame := ⟨a.top,a.key,a.width,c.model.regs⟩

def Args.check (a : Args) (c : Cut) (dt : File) : Prop :=
  let f := a.frame c
  c.pc = headPC ∧ dt.size < 2^32 ∧ a.limit ≤ dt.size ∧
    a.width.toNat ≤ initRoSize ∧ f.valid (scanMask dt) ∧
    c.model.regs.get 3 = .reg 3 ∧ c.model.regs.get 2 = .lit f.sp ∧
    c.model.regs.get 9 = .lit a.width ∧ c.model.regs.get 18 = .lit a.key ∧
    c.model.regs.get 10 = .lit (addr (a.limit-a.pos)) ∧
    Iterator.word c.cells (f.sp+0) (.ptr (addr a.pos)) ∧
    Iterator.word c.cells (f.sp+8) (.lit (addr (a.limit-a.pos))) ∧
    Iterator.word c.cells (f.sp+32) (.lit KA.deviceTree) ∧
    legal (f.sp+72) 1 Stack.localBank = true ∧ inStack (f.sp+72) 1 = true ∧
    clearAt (offset (f.sp+72)) c.cells = true ∧
    ∀ i : Reg, held i = true → plain (c.model.regs i) = true

instance (a : Args) (c : Cut) (dt : File) : Decidable (a.check c dt) := by
  unfold Args.check Iterator.word
  infer_instance

def args (c : Cut) : Option Args := do
  let .lit sp := c.model.regs.get 2 | none
  let .lit width := c.model.regs.get 9 | none
  let .lit key := c.model.regs.get 18 | none
  let .lit len := c.model.regs.get 10 | none
  let some (.ptr p) := Reloc.lookup (offset sp) 8 c.cells | none
  return ⟨offset sp,key,width,p.toNat,p.toNat+len.toNat⟩

structure Answer where
  input : Args
  fields : Nat
  field : Option Nat
  target : Cut

def Answer.correct (a : Answer) (img : Image) (dt : File) (c : Cut) :=
  let f := a.input.frame c
  Search f (f.data img dt) dt (scanMask dt) a.input.limit a.input.pos a.fields a.field

def lookup (img : Image) (dt : File) (c : Cut) : Option Answer := do
  let a ← args c
  guard (a.check c dt)
  let f := a.frame c
  let (n,q) ← decode f (f.data img dt) dt (scanMask dt) a.limit ((a.limit-a.pos)/4+1) a.pos
  return ⟨a,n,q,exit f c dt q⟩

/-- The first input is recovered once. Each subsequent parser entry,
the number of machine blocks, and the result state are derived. -/
theorem verified {ans : Answer} (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (ok : lookup img dt c = some ans) :
    ans.correct img dt c ∧ ∃ m, Segment img dt c ans.target m := by
  unfold lookup at ok
  obtain ⟨a,_,proof⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at proof
  split at proof <;> try contradiction
  rename_i entry
  obtain ⟨pc,small,size,_,valid,gp,sp,len,key,avail,p,l,tree,legal,stack,clear,ground⟩ := entry
  obtain ⟨_,_,proof⟩ := Option.bind_eq_some_iff.mp proof
  obtain ⟨⟨count,q⟩,decoded,eq⟩ := Option.bind_eq_some_iff.mp proof
  cases eq
  have search := decode_sound size decoded
  have start : Ready (a.frame c) c.model a.pos (a.limit-a.pos) :=
    ⟨⟨⟨sp,rfl,len,key,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      ⟨tree.slot,legal,stack,clear⟩,⟨p.slot,l.slot⟩⟩,avail⟩
  obtain ⟨m,t,path,result⟩ := search.run valid small size ro (.first start)
  have bound := valid.1.2.2.2.2.2
  have apart := valid.1.2.2.2.1
  refine ⟨search,m,?_⟩
  intro actual same
  exact Region.transport path pc gp ⟨Nat.le_trans apart (by omega),bound⟩
    (result.view start.toLive ground) result.known same

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
