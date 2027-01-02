import M0.Runtime.Format.KernelFields.Allocator
import M0.Runtime.Kspace.Table.Boot.Root
import M0.Runtime.Kspace.Table.Unlock.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.ISA

/-! Identify the extension word used for the boot descriptor leaves
and carry it to the start of permanent root construction. The allocator,
bounded logging, pool balance and root setup all preserve this word and
retain the later kernel mapping inputs. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open DirectMap.PTE.Encode (ISA)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a w : PAddr} {x : BitVec 32} {tree : Tree.Model}

/-- Connect the word to the descriptor-mapping trace, so subsequent
calls can use the same policy as the early page-table leaves. -/
def DescriptorPolicy (b : BootConfig) (r : FreeRAM) (tree : Tree.Model) (w : PAddr) :=
  ∃ z q, Mapping.Policy z w ∧
    Mapping.Reached b Leaf.done (Mapping.dest b)
      (Mapping.complete b w (Mapping.remaining b)) z r tree q

theorem allocatorISA (p : Plan b) (all : Input.mappedAll b)
    (h : Input.allocatorPost img b s t r tree) (seed : KernelFields.Seed s) :
    ∃ w, DescriptorPolicy b r tree w ∧ DirectMap.PTE.Encode.Initial t.mem w := by
  obtain ⟨_,prior,path⟩ := h
  rw [ite_eq_left all] at path
  obtain ⟨_,_,_,_,_,used,init,_,call,charge,complete,_,_⟩ := path
  rw [Input.borrowPost,ite_eq_left all.1] at prior
  obtain ⟨_,_,_,_,z,q,entry,walk,published,args,resumed,⟨w,policy,reached⟩,left⟩ := prior
  rw [Input.returnPost,ite_eq_left all.2] at left
  have last : Mapping.Policy q w := policy.keep reached.writes
  have kernel := seed.prepare entry walk published args resumed
  refine ⟨w,⟨z,q,policy,reached⟩,
    ⟨complete.keep (charge.keep (call.keep (init.keep (used.keep p (left.keep last.armed))))),
    complete.keep (charge.keep (call.keep (init.keep (used.keep p (left.keep last.isa)))))⟩,kernel.move ?_⟩
  intro addr len value cell old
  cases cell <;> exact complete.keep (charge.keep
    (call.keep (init.keep (used.keep p (left.keep (reached.writes.word old))))))

/-- Only after the kernel table call do the five top spill words
have their precise values. Initialize this part of the invariant once. -/
theorem firstISA (src : Refill.Source img b s) (h : Refill.Post img b s t) (cell : DirectMap.PTE.Encode.Initial s.mem w) :
    ISA t.mem w b.harts := by
  obtain ⟨_,miss,global⟩ := h.trace
  obtain ⟨_,_,_,done,step,_,refill,pool⟩ := miss.trace
  have upper := Record.Upper.ofSaved done.saved
  have shape := ((step.writes.toShape.trans refill.writes.toShape).trans pool.shape).trans global.shape
  refine ⟨⟨⟨h.keep cell.armed,h.keep cell.mask⟩,cell.kernel.move ?_⟩,h.cpu src,?_,
    shape.has upper.fp,shape.has upper.s1,shape.has upper.s2,shape.has upper.s3⟩
  · intro a k v f old
    cases f <;> exact h.keep old
  exact global.keep (pool.keep (refill.writes.keep (step.writes.keep upper.ra
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel) (by decide +kernel))

theorem refillISA (src : Refill.Source img b s) (h : Refill.Complete img b s t) (ordinary : ¬ Refill.recursive b)
    (cell : DirectMap.PTE.Encode.Initial s.mem w) : ISA t.mem w b.harts := by
  obtain ⟨u,trace,post⟩ := h
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨_,_,out,_,dispatch⟩ := post
  obtain ⟨_,j,_,issue,balance,progress⟩ := trace.trace
  have intact : Writes j.mem u.mem initStackPA initStackSize := balance.mem ▸ progress.stack
  obtain ⟨_,_,_,step,done⟩ := out.trace
  rw [dispatch.mem]
  apply (firstISA src issue.search cell).move
  intro addr len value c old
  cases c
  case' field f => cases f
  all_goals
    exact done.keep (step.shared (intact.keep (issue.keep old)
      (by decide +kernel)))

theorem Opened.keep (opened : Opened b s t a Next.tableSP x) (p : Plan b)
    (h : Client b s a Next.tableSP x) {q : PAddr} {k} {val : BitVec (8*k)}
    (word : Word s.mem q k val)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat) (hi : q.toNat + k ≤ Input.Tail.apPA.toNat)
    (outside : apart preemptPA 4 q k) : Word t.mem q k val := by
  obtain ⟨_,_,claim,clear,held⟩ := opened.trace
  obtain ⟨_,z,_,guard,locked,_,rfl,_⟩ := held.trace
  have gp := (clear.keep 3 (by decide)).trans (retained p h claim).1
  have inc := (guard.primary gp).2
  have frame := h.ready.frame
  obtain ⟨_,desc,args⟩ := claim.writes
  have published := desc.keep word (.inr (Nat.le_trans hi (frame.afterDataAt p 0 (by decide))))
  have placed := args.keep published (.inl (Nat.le_trans (by decide +kernel) lo))
  rw [← clear.mem] at placed
  have kept := inc.keep placed outside
  have lockedWord := locked.writes.keep kept (.inr (Nat.le_trans hi (Unlock.flag_high frame p)))
  exact (Enter.setupWrites z a Next.tableSP).keep lockedWord (.inl (Nat.le_trans (by decide +kernel) lo))

theorem Opened.isa (opened : Opened b s t a Next.tableSP x) (p : Plan b)
    (h : Client b s a Next.tableSP x) (cell : ISA s.mem w b.harts) : ISA t.mem w b.harts :=
  cell.move fun c old => opened.keep p h old c.bounds.1 c.bounds.2 c.counter

end M0.Runtime.Kspace.Table.Boot
