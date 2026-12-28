import M0.DeviceTree.CPU.Cpus
import M0.DeviceTree.CPU.Walk

/-! Link the processor search to the first iterator call. The search
stops before copying the iterator because the seven bytes after its flag
are uninitialized padding. The copy proof works for every choice of
those bytes and preserves all memory beyond the stack. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open Allocation Allocation.Processors Node.Cpus

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {r : RegMap}
  {st u : Bytes} {parent pos blocks : Nat}

namespace Enter

theorem held {b : BootConfig} {ro : Bytes} (h : Held b (memory st m))
    (outside : Allows (data dt ro) st u) : Held b (memory u m) := by
  apply h.keep (t := memory u m) rfl
  intro a n v w ha
  let src : Span := ⟨initStackPA,initStackSize,st⟩
  let dst : Span := ⟨initStackPA,initStackSize,u⟩
  by_cases hit : src.covers a n = true
  · rw [memory,head_word (s := dst) hit]
    refine Eq.trans ?_ ((head_word (s := src) hit).mp w)
    apply read_ext
    intro j _
    have lo : initStackPA.toNat + 0x3db0 ≤ Processors.base.toNat := by decide +kernel
    apply outside
    change decide (a.toNat - initStackPA.toNat + j < 0x3db0) = false
    exact decide_eq_false (by omega)
  rw [memory,cons_word (s := dst) hit]
  exact (cons_word (s := src) hit).mp w

theorem cursor {e : Env} {t : Model} (base : e.base = Rust.linearVA pa)
    (answer : Answer dt parent pos t) (mem : Match e u t.cells) :
    Child.Cursor u pa dt 0x3d60 parent pos := by
  obtain ⟨_,_,_,ptr,len,tree,start,sz,flag⟩ := answer
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [mem.lookup ptr,trunc8,Child.ptr,Value.eval,base]; rfl
  · change read u 0x3d68 8 = _
    rw [mem.lookup len,trunc8]; rfl
  · have h := mem.lookup flag
    simp [Early.read,Value.eval,trunc] at h
    exact h
  · change read u 0x3d80 8 = _
    rw [mem.lookup tree,trunc8]; rfl
  · change read u 0x3d88 8 = _
    rw [mem.lookup start,trunc8,Child.ptr,Value.eval,base]; rfl
  change read u 0x3d90 8 = _
  rw [mem.lookup sz,trunc8]; rfl

theorem moved (h : Buffer.Moved (memory st m) (memory u m) 10)
    (src : Child.Cursor st pa dt 0x3d60 parent pos) :
    Child.Cursor u pa dt 0x3db0 parent pos :=
  ⟨⟨(h.read 0 (by decide)).trans src.current.ptr,(h.read 1 (by decide)).trans src.current.len⟩,
    h.flag.trans src.active,(h.read 4 (by decide)).trans src.tree,
    (h.read 5 (by decide)).trans src.outer.ptr,(h.read 6 (by decide)).trans src.outer.len⟩

theorem copy {e : Env} {b : BootConfig} {t : Model} (p : Plan b allowHigh)
    (base : e.base = Rust.linearVA pa) (h : Held b (memory st m)) (gp : bootGP e.regs)
    (answer : Answer dt parent pos t) (mem : Match e st t.cells) :
    ∃ v w, program.run b.ram Buffer.startPC (t.state e st m) 21 =
      some (KA.fdtChild, Stack.frame v w m) ∧ Child.At true b m pa dt 0 parent pos v w := by
  have stack : (t.regs.eval e).get 2 = sp := by rw [Regs.eval_get,answer.1]; rfl
  have src : (t.regs.eval e).get 8 = Buffer.src := by rw [Regs.eval_get,answer.2.2.1]; rfl
  have preserved : bootGP (t.regs.eval e) := by
    rw [bootGP,Regs.eval_get,answer.2.1]
    exact gp
  obtain ⟨v,w,run,args,post,words⟩ := Buffer.copied p stack preserved src h
  exact ⟨v,w,run,⟨args.link,args.sp,args.out,args.ptr⟩,moved words (cursor base answer mem),
    rfl,args.gp,post⟩

end Enter

theorem Files.enterCpus (f : Files i img m) (p : Plan i.config allowHigh)
    (h : AtCpus i.config (Stack.frame r st (Node.blob pa dt :: m)))
    (desc : Node.Descriptor (memory st (Node.blob pa dt :: m)) pa dt)
    (ok : Enter.check img dt parent pos blocks = true) :
    ∃ t u, program.run i.config.ram KA.cpus (Stack.frame r st (Node.blob pa dt :: m)) (blocks+21) =
      some (KA.fdtChild,Stack.frame t u (Node.blob pa dt :: m)) ∧
      Child.At true i.config (Node.blob pa dt :: m) pa dt 0 parent pos t u := by
  obtain ⟨e,base,eq⟩ := environment i (j := 0) f.mapped (Nat.zero_le _) rfl r
  subst r
  have posEq : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have acc := Enter.access f p posEq desc
  unfold Enter.check at ok
  split at ok
  case h_1 => cases ok
  rename_i pc model trace
  obtain ⟨eq,valid⟩ := Bool.and_eq_true_iff.mp ok
  rw [beq_iff_eq] at eq
  subst pc
  have initial : Match e st Enter.initial.cells := by intro c hc; cases hc
  obtain ⟨u,run,mem,outside⟩ := run_eq acc initial trace
  rw [Enter.entered h] at run
  have frame := Enter.held (st := st) (m := Node.blob pa dt :: m) h.data outside
  obtain ⟨v,w,copy,post⟩ := Enter.copy p posEq frame h.gp (of_decide_eq_true valid) mem
  exact ⟨v,w,Replay.Program.chain run copy,post⟩

end M0.Runtime.Reloc
