import M0.DeviceTree.CPU.Child

/-! Transport the iterator's saved registers and output words to the
concrete caller. Bytes outside its spill area, cursor and result survive. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child

structure Cursor (st : Bytes) (pa : PAddr) (dt : File) (c parent pos : Nat) : Prop where
  current : Node.Property.Slice st c pa dt pos
  active : st (c+72) = 0
  tree : read st (c+32) 8 = KA.deviceTree
  outer : Node.Property.Slice st (c+40) pa dt parent

structure Call (f : Frame) (r : RegMap) : Prop where
  ra : r.get 1 = f.ret
  sp : r.get 2 = Stack.addr f.sp
  out : r.get 10 = Stack.addr f.out
  arg : r.get 11 = Stack.addr f.cursor

structure Result (f : Frame) (s : Step) (pa : PAddr) (dt : File) (r t : RegMap) (st u : Bytes) :
    Prop where
  returned : Node.Property.Returned r t
  current : Node.Property.Slice u f.cursor pa dt s.stop
  name : read u f.out 8 = location pa (s.name dt)
  length : read u (f.out+8) 8 = Ascii.idx s.length
  tree : read u (f.out+16) 8 = KA.deviceTree
  fields : Node.Property.Slice u (f.out+24) pa dt s.props
  outside : ∀ j, writable f j = false → u j = st j

variable {f : Frame} {s : Step} {dt : File} {pa : PAddr} {r t : RegMap}
  {st u : Bytes} {model : Model} {e : Env} {img : Image}

theorem Call.regs_eq (a : Call f e.regs) : (regs f).eval e = e.regs := by
  simp only [regs,Regs.eval_set,Value.eval]
  change (((e.regs.set 1 _).set 2 _).set 10 _).set 11 _ = _
  rw [set_known _ _ _ a.ra,set_known _ _ _ a.sp,set_known _ _ _ a.out,set_known _ _ _ a.arg]

theorem entered (pos : e.base = Rust.linearVA pa)
    (cur : Cursor st pa dt f.cursor s.parent s.pos) :
    Match e st (start f s dt).cells := by
  intro c hc
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Cell.agrees,ptr,len,Value.eval,trunc8,pos]
  · exact cur.current.ptr
  · exact cur.current.len
  · simp [Early.read,cur.active,trunc]
  · exact cur.tree
  · exact cur.outer.ptr
  exact cur.outer.len

theorem answer (pos : e.base = Rust.linearVA pa) (a : Call f e.regs)
    (pr : Answer f s dt model) (mem : Match e u model.cells)
    (outside : ∀ j, writable f j = false → u j = st j) :
    Result f s pa dt e.regs (model.regs.eval e) st u := by
  obtain ⟨ra,sp,⟨gp,tp,fp,s1,s2,saved⟩,ptr',len',name,length,device,props,remaining⟩ := pr
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,⟨?_,?_⟩,outside⟩
  · rw [Regs.eval_get,ra,a.ra]; rfl
  · rw [Regs.eval_get,sp,a.sp]; rfl
  · rw [Regs.eval_get,gp]; rfl
  · rw [Regs.eval_get,tp]; rfl
  · rw [Regs.eval_get,fp]; rfl
  · rw [Regs.eval_get,s1]; rfl
  · rw [Regs.eval_get,s2]; rfl
  · intro d lo hi
    rw [Regs.eval_get,saved d lo hi,RegMap.get,ite_eq_right (by
      intro h; subst d; revert lo; decide)]
    rfl
  · rw [mem.lookup ptr',trunc8,ptr,Value.eval,pos]; rfl
  · rw [mem.lookup len',trunc8]; rfl
  · rw [mem.lookup name,trunc8,Value.eval,pos]; rfl
  · rw [mem.lookup length,trunc8]; rfl
  · rw [mem.lookup device,trunc8]; rfl
  · rw [mem.lookup props,trunc8,ptr,Value.eval,pos]; rfl
  change read u (f.out+32) 8 = _
  rw [mem.lookup remaining,trunc8]
  rfl

theorem runChild {machine : MachineConfig} {fw : Nat} (i : Input machine dt pa fw) {m : Memory}
    (inside : Stack.localBank.Within i.config.ram) (above : Stack.localBank.limit < pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (pub : Node.PublishedFrom pa dt m img)
    (reader : Node.Property.Reader i.config.ram (Node.blob pa dt :: m) pa dt)
    (args : Call f r) (cur : Cursor st pa dt f.cursor s.parent s.pos)
    (h : check img dt f s = true) :
    ∃ t u, program.run i.config.ram KA.fdtChild (Stack.frame r st (Node.blob pa dt :: m)) s.blocks =
      some (f.ret,Stack.frame t u (Node.blob pa dt :: m)) ∧ Result f s pa dt r t st u := by
  obtain ⟨e,base,eq⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl r
  subst r
  have pos : e.base = Rust.linearVA pa := by rw [base,location]; simp
  obtain ⟨rest,rfl⟩ := pub
  have acc := rawAccess i pos inside above mapped reader (allow := writable f)
  unfold check at h
  split at h
  case h_1 => cases h
  rename_i pc model exec
  obtain ⟨hp,pr⟩ := Bool.and_eq_true_iff.mp h
  rw [beq_iff_eq] at hp
  subst pc
  obtain ⟨u,run,mem,outside⟩ := run_eq acc (entered pos cur) exec
  have hs (m : Memory) : (start f s dt).state e st m = Stack.frame e.regs st m := by
    simp only [Model.state,start,args.regs_eq]
  rw [hs] at run
  exact ⟨_,u,run,answer pos args (of_decide_eq_true pr) mem outside⟩

end Child

end M0.Runtime.Reloc
