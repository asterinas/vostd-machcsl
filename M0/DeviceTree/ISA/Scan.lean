import M0.Runtime.Reloc.File
import M0.DeviceTree.ISA.Isa

/-! Compute both ISA words from a relocated string in the live DTB. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Isa

structure Args (r : RegMap) (st : Bytes) (p : PAddr) : Prop where
  sp : r.get 2 = KernelInit.frameSP
  one : r.get 9 = 1
  ptr : read st (off+0x128) 8 = p
  length : read st (off+0x130) 8 = 121
  names : r.get 22 = table
  four : r.get 27 = 4
  rv32 : read st (off+0x50) 8 = 0x32337672
  sep : read st (off+0x58) 8 = 0x5f0000005f
  limit : read st (off+0x60) 8 = 0xb20

structure Done (r t : RegMap) (st u : Bytes) : Prop where
  sp : t.get 2 = KernelInit.frameSP
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  fp : t.get 8 = r.get 8
  one : t.get 9 = 1
  length : t.get 18 = 116
  last : t.get 21 = 111
  four : t.get 27 = 4
  low : read u (off+0x40) 8 = KernelInit.Isa.low
  high : read u (off+0x18) 8 = KernelInit.Isa.high
  outside : ∀ j, writable j = false → u j = st j

variable {e : Env} {st u : Bytes} {m : Memory} {t : Model} {ro : Bytes} {bank : RamBank}

theorem Args.regs_eq (a : Args e.regs st e.base) : regs.eval e = e.regs := by
  simp only [regs,Regs.eval_set,Value.eval]
  change (((e.regs.set 2 _).set 9 _).set 22 _).set 27 _ = _
  rw [set_known _ _ _ a.sp,set_known _ _ _ a.one,set_known _ _ _ a.names,set_known _ _ _ a.four]

theorem Args.mem (a : Args e.regs st e.base) : Match e st start.cells := by
  intro v hv
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp only [cell,Cell.agrees,Value.eval,trunc8,a.rv32,a.sep,a.limit,a.length,a.ptr]
  exact (BitVec.add_zero _).symm

theorem output (pr : project t = result) (mem : Match e u t.cells)
    (ok : Allows (input ro) st u) : Done e.regs (t.regs.eval e) st u := by
  simp only [project,result,Output.mk.injEq] at pr
  obtain ⟨sp,gp,tp,fp,one,len,last,four,lo,hi⟩ := pr
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ok⟩
  all_goals first
    | rw [mem.lookup lo,trunc8]; rfl
    | rw [mem.lookup hi,trunc8]; rfl
    | simp only [Regs.eval_get,sp,gp,tp,fp,one,len,last,four,Value.eval]; try rfl

theorem scan (acc : Access e (input ro) bank m) (a : Args e.regs st e.base) :
    ∃ r u, program.run bank entry (Stack.frame e.regs st m) count =
      some (exitPC,Stack.frame r u m) ∧ Done e.regs r st u := by
  obtain ⟨⟨pc,t⟩,run,eq⟩ := Option.map_eq_some_iff.mp (certificate ro)
  obtain ⟨rfl,pr⟩ := Prod.mk.inj eq
  obtain ⟨u,h,mem,allows⟩ := run_eq acc a.mem run
  have hs : start.state e st m = Stack.frame e.regs st m := by
    simp only [Model.state,start,a.regs_eq]
  rw [hs] at h
  exact ⟨_,u,h,output pr mem allows⟩

def roOK (ro : Bytes) :=
  KernelInit.Isa.roTable.matchesBytes ro && KernelInit.Isa.roNames.matchesBytes ro

theorem ro_eq (h : roOK ro = true) : KernelInit.Isa.projectRO ro = ro := by
  obtain ⟨ht,hn⟩ := Bool.and_eq_true_iff.mp h
  change KernelInit.Isa.roNames.overlay (KernelInit.Isa.roTable.overlay ro) = ro
  rw [Sample.overlay_eq _ _ ht,Sample.overlay_eq _ _ hn]

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  (i : Input machine dt pa fw) {j : Nat} {r : RegMap}

theorem fromFile (mapped : pa.toNat + dt.size ≤ 2^39)
    (inside : Stack.localBank.Within i.config.ram) (above : Stack.localBank.limit < pa.toNat)
    (aligned : j % 8 = 0) (slice : Slice dt j size text) (image : roOK ro = true)
    (a : Args r st (location pa j)) (m : Memory) :
    let mem := Node.blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m
    ∃ t u, program.run i.config.ram entry (Stack.frame r st mem) count =
      some (exitPC,Stack.frame t u mem) ∧ Done r t st u := by
  obtain ⟨e,base,eq⟩ := environment i mapped (Nat.le_trans (Nat.le_add_right j _) slice.1) aligned r
  subst r
  rw [← base] at a
  have h := scan (Access.file i (d := input ro) base slice inside above mapped m (by
    intro _ _ _ _ no
    cases no)) a
  have hr : (input ro).ro = ro := ro_eq image
  rw [hr] at h
  exact h

end Isa

end M0.Runtime.Reloc
