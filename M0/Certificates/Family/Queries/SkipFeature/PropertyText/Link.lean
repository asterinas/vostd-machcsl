import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Proof

/-! Recover the ABI of NodeProperty::as_str from the caller. The value
belongs to the probe mask because, unlike field lookup, this call may
read the CPU's status bytes. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter.Validate (Args Success Text)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc : PAddr} {v : Value}
  {j len n k : Nat}

variable {c : Cut}

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.Kept.same
  M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value
  M0.Runtime.Reloc.Family.Queries.SkipFeature.cells from M0.Certificates.Family.Queries.SkipFeature.Registers

def regs (r : Regs) (j n : Nat) : Regs := fun i =>
  if i = 10 then .ptr (addr j) else
  if i = 11 then .lit (addr n) else
  if preserved i && plain (r i) then r i else .reg i

def Frame.target (f : Frame) (c : Cut) (j n : Nat) :=
  Cut.freeze (jumpPc f.ret) ⟨regs c.model.regs j n,c.cells.filter f.region.stable⟩

private theorem view (h : Input f c.model j len) (out : Output f c.model.regs t j n) :
    Substitution.cut t.regs (f.target c j n) =
      Cut.freeze (jumpPc f.ret) ⟨t.regs,[] ++ c.cells.filter f.region.stable⟩ := by
  have kept : Kept c t :=
    ⟨out.ra.trans h.ret.symm,out.sp.trans h.stack.symm,out.s0,out.s1,out.s2,out.s3,out.high⟩
  have same : Substitution.regs t.regs (regs c.model.regs j n) = t.regs := by
    funext i
    simp only [Substitution.regs,regs]
    split
    · subst i;exact out.ptr.symm
    split
    · subst i;exact out.len.symm
    split
    · rename_i ok
      obtain ⟨hold,fixed⟩ := Bool.and_eq_true_iff.mp ok
      exact (M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value fixed t.regs).trans
        (M0.Runtime.Reloc.Family.Queries.SkipFeature.Kept.same kept i hold).symm
    rfl
  rw [Substitution.cut,Frame.target,Cut.thaw]
  simp only [Substitution.model,same,M0.Runtime.Reloc.Family.Queries.SkipFeature.cells]
  rfl

structure Slice where
  frame : Frame
  pos : Nat
  size : Nat

def Slice.check (a : Slice) (dt : File) (c : Cut) :=
  let f := a.frame
  c.pc = KA.nodeString ∧ dt.size < 2^64 ∧ a.pos+a.size ≤ dt.size ∧
    (probeMask dt).outside a.pos a.size ∧
    (∀ i : Fin a.size, (Dtb.byte dt (a.pos + i.val)).toNat < 128) ∧
    f.top%8 = 0 ∧ 128 ≤ f.top ∧ f.top ≤ Stack.size ∧ f.top ≤ 0x3ee8 ∧
    f.top ≤ offset (f.prop+16) ∧ f.top ≤ offset (f.prop+24) ∧
    c.model.regs.get 3 = .reg 3 ∧ c.model.regs.get 2 = .lit f.sp ∧
    c.model.regs.get 1 = .lit f.ret ∧ c.model.regs.get 10 = .lit f.prop ∧
    Iterator.word c.cells (f.prop+16) (.ptr (addr a.pos)) ∧
    Iterator.word c.cells (f.prop+24) (.lit (addr a.size))

instance (a : Slice) (dt : File) (c : Cut) : Decidable (a.check dt c) := by
  unfold Slice.check Iterator.word
  infer_instance

def args (c : Cut) : Option Slice := do
  let .lit sp := c.model.regs.get 2 | none
  let .lit prop := c.model.regs.get 10 | none
  let .lit ra := c.model.regs.get 1 | none
  let some (.ptr pos) := Reloc.lookup (offset (prop+16)) 8 c.cells | none
  let some (.lit n) := Reloc.lookup (offset (prop+24)) 8 c.cells | none
  return ⟨⟨offset sp,prop,ra⟩,pos.toNat,n.toNat⟩

def read (dt : File) (c : Cut) : Option Cut := do
  let a ← args c
  if a.check dt c then
    return a.frame.target c a.pos (trim (Dtb.byte dt) a.pos a.size)
  else none

theorem verified {target : Cut} (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (ok : read dt c = some target) : ∃ n, Segment img dt c target n := by
  unfold read at ok
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i check
  cases ok
  obtain ⟨pc,small,size,outside,ascii,al,lo,hi,bounds,start,finish,gp,sp,ra,arg,p,l⟩ := check
  let f := a.frame
  let d := f.region.data img dt
  have allow (i : Nat) (lt : i < f.top) : d.writable i = true :=
    decide_eq_true (Or.inl lt)
  obtain ⟨slot,area,low⟩ := Walk.validator (d:=d) f.top al lo hi allow
  have space : Space f d := ⟨slot,area,low,start,finish⟩
  have text : Text (probeMask dt) d a.pos a.size :=
    ⟨size,small,fun i lt => ascii ⟨i,lt⟩,outside,fun _ => ro⟩
  have h : Input f c.model a.pos a.size := ⟨sp,ra,arg,p.slot,l.slot⟩
  obtain ⟨n,t,path,out⟩ := run h space text
  refine ⟨n,transportWith (writes:=f.region.write) (keep:=f.region.stable) path pc gp
    (Region.inside (r:=f.region) ⟨bounds,by change 0+0 ≤ 0x3ee8;decide⟩) Region.kept (view h out)
    (by intro x hx;cases hx) (fun h => h)⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
