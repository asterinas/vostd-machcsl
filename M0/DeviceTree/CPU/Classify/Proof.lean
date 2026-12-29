import M0.DeviceTree.CPU.Classify.Spec

/-! A successful name classification runs from nodePC to the requested
branch, preserving the entire stack and the live iterator registers. -/
namespace M0.Runtime.Reloc.Classify
open MachCSL LeanRV64D M0.Early Allocation.Processors

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {dt src : File} {img : Image} {pos len i : Nat} {cpu : Bool}

/-- Only the aligned name window matters, even when other properties,
the RAM tuple or the payload of another CPU node have changed. -/
theorem check_eq (size : dt.size = src.size)
    (same : ∀ j < span pos len, dt.byte (base pos+j) = src.byte (base pos+j)) :
    check img dt pos len cpu = check img src pos len cpu := by
  have identical : data img dt pos len = data img src pos len := by
    unfold data
    congr 1
    funext j
    split
    · rename_i hj
      rw [Dtb.byte,Dtb.byte,same _ hj]
    rfl
  rw [check,check,identical,size]

theorem seek_run {d : Data} {pc stop : PAddr} {s t : Model} {fuel : Nat}
    (hit : seek d stop pc s fuel = some t) :
    ∃ n, run program d pc s n = some (stop,t) := by
  induction fuel generalizing pc s with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at hit
    split at hit
    · rename_i e
      obtain rfl := beq_iff_eq.mp e
      obtain rfl := Option.some.inj hit
      exact ⟨0,rfl⟩
    obtain ⟨⟨q,u⟩,e,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨k,r⟩ := ih h
    exact ⟨k+1,by rw [run,e]; exact r⟩

variable {e : Env} {pa : PAddr} {b : BootConfig} {m : Memory} {st : Bytes}

private theorem ptr_eq (start : e.base = location pa (base pos)) :
    e.base + Ascii.idx (pos%8) = location pa pos := by
  rw [start,location,location,Ascii.idx,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [show base pos + pos%8 = pos by unfold base; omega]

private theorem regs_eq (start : e.base = location pa (base pos))
    (live : Live e.regs i) (ptr : e.regs.get 20 = location pa pos) :
    (regs pos).eval e = e.regs := by
  simp only [regs,Regs.eval_set,Value.eval,ptr_eq start]
  change (((((e.regs.set 2 _).set 9 _).set 20 _).set 23 _).set 24 _).set 25 _ = _
  rw [set_known _ _ _ live.stack,set_known _ _ _ live.cpu,set_known _ _ _ ptr,
    set_known _ _ _ live.threshold,set_known _ _ _ live.marker,set_known _ _ _ live.three]

private theorem kept {r : Regs} (start : e.base = location pa (base pos))
    (live : Live e.regs i) (h : saved pos len r) :
    Live (r.eval e) i ∧ (r.eval e).get 20 = location pa pos ∧
      (r.eval e).get 27 = Ascii.idx len := by
  obtain ⟨sp,gp,count,key,typ,name,f,t,limit,marker,three,n⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [Regs.eval_get,sp]; rfl
  · unfold bootGP
    rw [Regs.eval_get,gp]
    exact live.gp
  · rw [Regs.eval_get,count]; exact live.count
  · rw [Regs.eval_get,key]; rfl
  · rw [Regs.eval_get,typ]; exact live.type
  · rw [Regs.eval_get,f]; exact live.fromPtr
  · rw [Regs.eval_get,t]; exact live.toPtr
  · rw [Regs.eval_get,limit]; rfl
  · rw [Regs.eval_get,marker]; rfl
  · rw [Regs.eval_get,three]; rfl
  · rw [Regs.eval_get,name]; exact ptr_eq start
  rw [Regs.eval_get,n]; rfl

theorem execute {machine : MachineConfig} {fw : Nat} {x : Input machine dt pa fw} {r : RegMap}
    (f : Files x img m) (h : check img dt pos len cpu = true)
    (live : Live r i) (ptr : r.get 20 = location pa pos)
    (size : Early.read st 0x3e08 8 = Ascii.idx len) :
    ∃ k t, program.run x.config.ram nodePC (Stack.frame r st (Node.blob pa dt :: m)) k =
      some (dest cpu,Stack.frame t st (Node.blob pa dt :: m)) ∧
      Live t i ∧ t.get 20 = location pa pos ∧ t.get 27 = Ascii.idx len := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨bound,ok⟩ := h
  obtain ⟨model,hit,good⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨k,path⟩ := seek_run hit
  obtain ⟨e,start,rfl⟩ := environment x (j := base pos) f.mapped
    (by unfold base; omega) (by unfold base; omega) r
  have block : Slice dt (base pos) (data img dt pos len).size (data img dt pos len).text := by
    refine ⟨?_,?_⟩
    · change base pos + span pos len ≤ dt.size
      unfold base span
      omega
    intro j hj
    exact (ite_eq_left hj).symm
  obtain ⟨rest,rfl⟩ := f.published
  have acc := Access.file x start block f.inside f.above f.mapped
    (⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest)
    (by intro _ _ _ _ impossible; contradiction)
  have matched : Match e st (initial pos len).cells := by
    intro cell hc
    obtain rfl := List.mem_singleton.mp hc
    rw [Cell.agrees,trunc8]
    exact size
  obtain ⟨u,exec,_,outside⟩ := run_eq acc matched path
  have same : u = st := funext fun j => outside j rfl
  subst u
  have entry := regs_eq start live ptr
  simp only [Model.state,initial,entry] at exec
  exact ⟨_,_,exec,kept start live (of_decide_eq_true good)⟩

end M0.Runtime.Reloc.Classify
