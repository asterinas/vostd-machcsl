import M0.Certificates.Family.Queries.SkipFeature.Registers

/-! The recursive call may write its scratch frame and the shared
cursor. Lift its symbolic run to the extension initializer's memory
and retain the disjoint caller cells, including sub-word flags. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {a : Site} {img : Image} {src dt : File} {c t : Cut} {q : Model}
  {j limit stop depth n : Nat}

abbrev Segment (img : Image) (src : File) :=
  FindNext.Cpus.ISA.Segment img src (probeMask src)


variable {r : Region}

theorem Region.descriptor (r : Region) (img : Image) (src : File) :
    SkipProperty.Descriptor (r.data img src) src := by
  have h := SkipProperty.argsDescriptor img src
  exact ⟨h.text,h.size,h.beginAt,h.bytes⟩

private theorem untouched {e : Env} {st u : Bytes} (safe : Allows (r.data img dt) st u)
    (mem : Match e st c.cells) : Match e u (c.cells.filter r.stable) := by
  intro x hx
  obtain ⟨old,ok⟩ := List.mem_filter.mp hx
  simp only [Region.stable,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  apply Eq.trans _ (mem x old)
  apply Allocation.read_ext
  intro i hi
  apply safe
  rw [Region.data]
  change r.write _ = false
  rw [Region.write,decide_eq_false_iff_not]
  omega

private theorem weaken {st u : Bytes} (bounds : r.top ≤ 0x3ee8 ∧ r.point+r.width ≤ 0x3ee8)
    (safe : Allows (r.data img dt) st u) : Allows (Feature.data img dt) st u := by
  intro i hi
  apply safe
  change decide (i < 0x3ee8) = false at hi
  obtain ⟨lo,hi'⟩ := bounds
  change r.write i = false
  rw [Region.write,decide_eq_false_iff_not]
  rw [decide_eq_false_iff_not] at hi
  omega


/-- Transfer a call over the scan mask to every selected CPU probe.
The result words are known in the output memory. Other caller bytes
are retained by disjointness from the call's writable region. -/
theorem Region.transfer {start pc : PAddr} {words : Cells}
    (path : Family.run (scanMask src) (r.data img src) start c.model n = some (pc,q))
    (entry : c.pc = start) (global : c.model.regs.get 3 = .reg 3)
    (bounds : r.top ≤ 0x3ee8 ∧ r.point+r.width ≤ 0x3ee8)
    (out : Kept c q) (call : ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true)
    (fixed : words.map (Substitution.cell q.regs) = words)
    (known : ∀ x ∈ words, Reloc.lookup x.pos x.width q.cells = some x.value) :
    Segment img src c (r.target c pc words) n := by
  intro dt agree
  have gp := (FindNext.Registers.fixed path).1.trans global
  have congr := agree.toScan.features img
  have comp : Compatible (scanMask src) (r.data img src) (r.data img dt) :=
    ⟨congr.size,congr.ro,rfl,congr.extra,congr.text⟩
  refine ⟨q.regs,?_,gp⟩
  rw [Region.specialize out call fixed]
  intro e bank m st acc mem
  have access : Access e (r.data img dt) bank m := ⟨acc.extra,acc.inside,acc.text,acc.ro⟩
  obtain ⟨u,run,post,safe⟩ := run_eq access mem (comp.run_ok path)
  refine ⟨u,?_,?_,weaken bounds safe⟩
  · rw [entry,Cut.thaw]
    exact run
  intro x hx
  change x ∈ words ++ c.cells.filter r.stable at hx
  rcases List.mem_append.mp hx with first | tail
  · exact post.lookup (known x first)
  exact untouched safe mem x tail

theorem transfer (path : Family.run (scanMask src) (a.data img src) KA.skipNode c.model n =
      some (jumpPc a.ret,q)) (entry : a.call c limit j) (space : a.space depth)
    (out : Result c.model q a.stack a.cursor a.ret limit stop) :
    Segment img src c (a.target c limit stop) n := by
  obtain ⟨pc,stack,_,ra,_,gp,_,_,ground⟩ := entry
  obtain ⟨_,_,_,lo,_,bound,p,l⟩ := space
  have kept : Kept c q :=
    ⟨out.out.ra.trans ra.symm,out.out.stack.trans stack.symm,out.out.s0,
      out.out.s1,out.out.s2,out.out.s3,out.high⟩
  unfold Site.target
  intro dt agree
  refine Region.transfer (words:=a.words limit stop) path pc gp ⟨?_,bound⟩ kept ground ?_ ?_ agree
  · change a.top+16 ≤ 0x3ee8
    omega
  · rfl
  have one := out.out.ptr.known
  have two := out.out.left.known
  rw [p] at one
  rw [l] at two
  intro x hx
  simp only [Site.words,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact one
  exact two

end M0.Runtime.Reloc.Family.Queries.SkipFeature
