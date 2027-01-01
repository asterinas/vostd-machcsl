import M0.Certificates.Family.Queries.Iterator.Restore

/-! A matching header may precede any decoded subtree. Use the same
structural run for every nested call. Its length is an output. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree)
open SkipEnter.Properties (capacitySplit)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable {img : Image} {dt : File} {f : Child.Frame} {s : Child.Step}
  {cs : Cells} {q : Model} {n stop depth : Nat}

private theorem writable (f : Child.Frame) (i : Nat)
    (ok : i < top f+16 ∨ f.cursor ≤ i ∧ i < f.cursor+16)
    (lo : 192 ≤ top f) : (data img dt f).writable i = true := by
  change Child.writable f i = true
  simp only [Child.writable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold top at *
  omega

private theorem descriptor (img : Image) (dt : File) (f : Child.Frame) :
    SkipProperty.Descriptor (data img dt f) dt := by
  have h := SkipProperty.argsDescriptor img dt
  exact ⟨h.text,h.size,h.beginAt,h.bytes⟩

private theorem ofRun {t : Model}
    (run : Family.run (scanMask dt) (data img dt f) KA.fdtChild (Child.start f s dt)
      s.blocks = some (f.ret,t)) (answer : Child.Answer f s dt t) :
    Family.child img dt f s = true := by
  unfold Family.child
  unfold data at run
  rw [run]
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,decide_eq_true answer⟩

/-- The symbolic iterator step includes the header, recursive traversal
and exact caller-selected JALR. No trace or instruction budget is passed
for the recursive traversal. -/
theorem execute (ro : SkipReturn.MaskLiteral (data img dt f))
    (header : Family.run (scanMask dt) (data img dt f) KA.fdtChild (Child.start f s dt) n =
      some (KA.skipNode,q))
    (ready : call dt f s q) (space : room dt f s stop depth)
    (parsed : Tree.decode dt (scanMask dt) (limit dt) (stream dt s) true = some (stop,depth)) :
    ∃ k, Family.child img dt f {s with blocks := k} = true := by
  obtain ⟨small,size,signed,finish,al,ptr,space,below,fit,off,len,eqBase,eqSP,eqRet⟩ := space
  obtain ⟨ret,stack,cur,caller,first,left,saved,record,high⟩ := ready
  have entry : SkipEnter.Function.Input q (sp f) (cursor f) back (stream dt s) (limit dt) :=
    ⟨stack,cur,ret,first.slot,left.slot⟩
  obtain ⟨cap,scratch,frames⟩ := capacitySplit (d:=data img dt f)
    (fun i h => writable f i h (by omega)) al ptr space below fit
  obtain ⟨_,tree⟩ := Tree.ofBytes size parsed
  obtain ⟨m,t,skip,result⟩ := SkipEnter.Properties.run
    (d:=data img dt f) (dt:=dt) ⟨rfl,rfl,small⟩ ro (descriptor _ _ _) size signed cap
    entry caller tree scratch frames
  change SkipEnter.Function.Result q t (sp f) (cursor f) back (limit dt) stop at result
  have stackBack := result.out.stack
  rw [eqBase] at stackBack
  obtain ⟨u,tail,ra,sp',s0,s1,s2,s3,regs,cells⟩ :=
    pop (mask:=scanMask dt) (d:=data img dt f) stackBack saved result.kept
  rw [eqRet] at tail
  rw [eqSP] at sp'
  have path : Family.run (scanMask dt) (data img dt f) KA.fdtChild (Child.start f s dt) (n+(m+2)) =
      some (f.ret,u) := by
    rw [run_split,header,Option.bind_some,run_split,skip,Option.bind_some,tail]
  obtain ⟨gp,tp⟩ := FindNext.Registers.fixed path
  have all : Child.Saved u.regs := by
    refine ⟨gp,tp,s0,s1,s2,?_⟩
    intro i lo hi
    by_cases one : i = 19
    · subst i; exact s3
    have ne : i.toNat ≠ 19 := fun e => one (BitVec.eq_of_toNat_eq e)
    have h : 20 ≤ i.toNat := by omega
    exact ((result.high.trans regs).preserved h hi).trans (high i h hi)
  have answer : Child.Answer f s dt u := by
    refine ⟨ra,sp',all,?_⟩
    rw [cells]
    have a := result.out.ptr.known
    have b := result.out.left.known
    rw [off,finish] at a
    rw [len,Nat.sub_sub,finish,limit,Nat.add_sub_add_left] at b
    obtain ⟨name,width,dev,props,rest⟩ := record
    exact ⟨a,b,name.after result.kept,width.after result.kept,dev.after result.kept,
      props.after result.kept,rest.after result.kept⟩
  exact ⟨n+(m+2),ofRun (s:={s with blocks := n+(m+2)}) path answer⟩

end M0.Runtime.Reloc.Family.Queries.Iterator
