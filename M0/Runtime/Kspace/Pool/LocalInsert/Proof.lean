import M0.Runtime.Kspace.Pool.LocalInsert.Effects
import M0.Runtime.Kspace.Pool.LocalInsert.Coverage

/-! Compose both `get_slot` calls, the descriptor CAS, assignment
of a list ID, the list splice and the whole return sequence. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Bare M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t : State} {base sp lo : PAddr} {k : Nat} {g l : Model}

def atReturn (b : BootConfig) (base lo : PAddr) (k : Nat) (l : Model) (t : State) :=
  Rear.counted b base lo k (Local.label l k) l.amount (l.heads k) t

def returned (r : RegMap) (u : State) : State := ⟨Callee.Frame.restored 192 r u.regs,u.mem⟩

theorem restoreRun (p : Plan b) (h : Ready b s base sp lo k g l)
    (out : Selected b s t base sp lo k g l) :
    Early.run (entry+388) (atReturn b base lo k l t) Rear.pop imageBank =
      some (jumpPc (s.regs.get 1),returned s.regs (atReturn b base lo k l t)) := by
  have stack := out.stack p h ((out.ready p h).effect p)
  have ptr : (atReturn b base lo k l t).regs.get 2 = sp := out.regs.1
  exact Callee.Frame.restore Rear.popLinked stack ptr
    (by rw [← h.ptr,BitVec.add_assoc,show (-192 : PAddr) + (192 : BitVec 12).signExtend 64 = 0#64 from rfl,
      BitVec.add_zero]) rfl

theorem post (p : Plan b) (h : Ready b s base sp lo k g l)
    (out : Selected b s t base sp lo k g l) :
    Post b s (returned s.regs (atReturn b base lo k l t)) base sp lo k g l := by
  have ready := out.ready p h
  have writes := ready.effect p
  have edit := out.effect h writes
  refine ⟨?_,edit.pub p h,fun hit => edit.has (h.space hit),
    edit.stored p h (out.counter p h writes) ready.amountOut (ready.bucketOut p),edit⟩
  intro i ok
  by_cases gp : i = 3
  · subst i; exact out.regs.2
  exact Callee.Frame.restored_regs 192 s.regs (atReturn b base lo k l t).regs i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok ⊢
    grind only)

theorem runAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {y}, Slot.Frame b y → ∀ i, i < 8 →
      Claim.Dynamic cpu cfg K (Slot.va y i) (Slot.pa b y i))
    (h : Ready b s base sp lo k g l) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b s t base sp lo k g l := by
  obtain ⟨u,front,active⟩ := start cpu hc bank p access dyn h
  obtain ⟨v,probe,check⟩ := Check.path cpu hc bank p access
    (fun f => dyn f 7 (by decide)) (h.checkReady p active)
  obtain ⟨t,dispatch,tag⟩ := Rear.dispatch cpu hc bank access (dyn h.frame 2 (by decide))
    (dispatchReady p h active check)
  have selected := selected (g := g) active check tag
  have splice := Rear.splicePath cpu hc bank p cov access dyn (reuse b lo k l) (selected.ready p h)
  have pop := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (restoreRun p h selected)
  refine ⟨_,Replay.Program.embedTransition ?_ (subset b lo k l),post p h selected⟩
  simpa only [Binary.path,route,Rear.route,List.append_assoc] using
    (front.append probe).append ((dispatch.append splice).append pop)

end M0.Runtime.Kspace.Pool.LocalInsert
