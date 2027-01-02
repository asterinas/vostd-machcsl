import M0.Certificates.Family.Queries.SkipFeature.Walk.View
import M0.Certificates.Family.Queries.SkipFeature.Walk.Nop

/-! Link the iterator from the pre-peek cut to one complete child return
or the end of /cpus. Only the live frame and its current cursor are
read from the caller. All intermediate call states are derived. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

variable {c target : Cut} {visit : Visit}

theorem Visit.run (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (small : dt.size < 2^32) (size : limit ≤ dt.size) (ok : f.valid)
    (h : Input f s j (limit-j)) (valid : Visit.Valid f dt (scanMask dt) limit j visit) :
    ∃ n t, Family.run (scanMask dt) (f.data img dt) start s n = some (visit.pc,t) ∧
      Visit.Post f limit t visit := by
  have source : Source (f.data img dt) dt := ⟨rfl,rfl,by omega⟩
  have space := Frame.space ok img dt
  cases visit with
  | finished =>
    obtain ⟨pos,room,tags⟩ := valid
    obtain ⟨n,t,path,out⟩ := unpad source space room (by omega) h tags
    exact ⟨n,t,path,out.stack⟩
  | child pos stop n =>
    obtain ⟨key,depth,room,tags,tree,width,fits⟩ := valid
    subst n
    obtain ⟨m,u,read,entry⟩ := unpad source space room (by omega) h tags
    obtain ⟨k,t,path,result⟩ := Walk.run ro small size ok entry tree fits
    refine ⟨m+k,t,?_,result⟩
    rw [run_split,read,Option.bind_some]
    exact path

theorem Visit.segment (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (small : dt.size < 2^32) (size : limit ≤ dt.size) (ok : f.valid)
    (pc : c.pc = start) (gp : c.model.regs.get 3 = .reg 3)
    (h : Input f c.model j (limit-j)) (valid : Visit.Valid f dt (scanMask dt) limit j visit) :
    ∃ n, Segment img dt c (visit.cut f limit c) n := by
  obtain ⟨n,t,path,result⟩ := Visit.run ro small size ok h valid
  have high := ok.2.2.2
  refine ⟨n,transportWith (writes:=f.write) (keep:=f.keep) path pc gp ?_ ?_
    (view result) (known result) (fun h => h.toScan)⟩
  · intro i bound
    rw [Frame.write,Region.inside (r:=f.stream) _ bound,Region.inside (r:=f.name) _ bound]
    · dsimp only [Frame.name]; omega
    · dsimp only [Frame.stream]; omega
  intro x i within lo hi
  obtain ⟨cursor,name⟩ := Bool.and_eq_true_iff.mp within
  rw [Frame.write,Region.kept cursor lo hi,Region.kept name lo hi]

structure Args where
  frame : Frame
  pos : Nat

def Args.check (a : Args) (dt : File) (c : Cut) : Prop :=
  let f := a.frame
  c.pc = start ∧ dt.size < 2^32 ∧ Iterator.limit dt ≤ dt.size ∧ f.valid ∧
    c.model.regs.get 3 = .reg 3 ∧ c.model.regs.get 2 = .lit f.sp ∧
    c.model.regs.get 8 = .lit f.cur ∧ c.model.regs.get 9 = .lit 1 ∧
    c.model.regs.get 27 = .lit 4 ∧
    Iterator.word c.cells (f.sp+200) (.ptr (addr a.pos)) ∧
    Iterator.word c.cells (f.sp+208) (.lit (addr (Iterator.limit dt-a.pos))) ∧
    Iterator.word c.cells (f.sp+232) (.lit KA.deviceTree) ∧
    Iterator.word c.cells (f.sp+240) (.ptr f.parent) ∧
    Iterator.word c.cells (f.sp+248) (.lit f.size)

instance (a : Args) (dt : File) (c : Cut) : Decidable (a.check dt c) := by
  unfold Args.check Iterator.word
  infer_instance

def args (c : Cut) : Option Args := do
  let .lit sp := c.model.regs.get 2 | none
  let some (.ptr p) := Reloc.lookup (offset (sp+200)) 8 c.cells | none
  let some (.ptr parent) := Reloc.lookup (offset (sp+240)) 8 c.cells | none
  let some (.lit len) := Reloc.lookup (offset (sp+248)) 8 c.cells | none
  return ⟨⟨offset sp,parent,len⟩,p.toNat⟩

def step (dt : File) (c : Cut) : Option Cut := do
  let a ← args c
  guard (a.check dt c)
  let visit ← decode a.frame dt (scanMask dt) (Iterator.limit dt) a.pos
  return visit.cut a.frame (Iterator.limit dt) c

theorem verified (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (ok : step dt c = some target) : ∃ n, Segment img dt c target n := by
  unfold step at ok
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i check
  obtain ⟨pc,small,size,space,gp,sp,cur,tag,nop,ptr,left,tree,parent,len⟩ := check
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,seen,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact Visit.segment ro small size space pc gp
    ⟨⟨sp,cur,tag,nop⟩,⟨tree.slot,parent.slot,len.slot⟩,ptr.slot,left.slot⟩ (sound size seen)

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
