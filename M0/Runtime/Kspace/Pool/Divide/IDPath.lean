import M0.Runtime.Kspace.Pool.Divide.Identity

/-! Link the AMO and the descriptor SD for both ID paths. The
counter advances exactly when the list label is zero. -/
namespace M0.Runtime.Kspace.Pool.Divide.Identity
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field)
open Iris
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {x old source : PAddr} {i : Nat}

theorem slots (h : Ready b s x i old source base cap) :
    Has (checked base s i old source).mem (Slot.pa b x 7) 8 := by
  have slot : Has s.mem (Slot.pa b x 7) 8 := ⟨_,h.tag⟩
  simp only [checked,assign]
  split
  · exact (slot.put _ _ _).put _ _ _
  exact slot

theorem incrementState (s : State) (source : PAddr) :
    State.mk (((loaded s 0).set 12 1).regs.set 12 source)
      (put ListId.counter 8 (source+1) s.mem) = counted s source := by
  simp only [loaded,State.set,counted,RegMap.set_set_same]
  rw [RegMap.set_comm _ 12 11 0 0 (by decide),RegMap.set_set_same]

variable (src : Target) [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va x 7) (Slot.pa b x 7))

include hc bank access dyn

theorem run (h : Ready b s x i old source base cap) :
    Binary.path phys K cpu cfg (labelPC src) (s.own cpu) (idRows src) (headPC src)
      ((result base b s x i old source).own cpu) := by
  have read := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (labelRun src h)
  have endRun := nextRun src h
  unfold idRows
  by_cases eq : old = 0
  · subst old
    rw [ite_eq_left rfl,ite_eq_left rfl] at endRun
    have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (freshRun src s)
    have count := ListId.incrementAt cpu hc access (amoPC src) (amoRow src) 12 26 12
      (s := (loaded s 0).set 12 1) h.counter rfl h.count
      (by cases src <;> rfl) (by cases src <;> decide +kernel)
    rw [show (amoRow src).npc (amoPC src) = checkPC src by cases src <;> kernel_rfl] at count
    erw [incrementState s source] at count
    have check := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun src h rfl)
    have store := Fill.store cpu hc access (s := checked base s i 0 source) dyn (tagPC src) (tagRow src)
      10 12 56 (identity 0 source) (congrArg (·+56) h.cursor) rfl (slots h)
      (by cases src <;> rfl) (by cases src <;> decide +kernel)
    have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ endRun
    cases src
    all_goals
      have path := (((start.append count).append check).append store).append finish
      exact read.append (Replay.Program.embedTransition path (fun _ hit => List.mem_append_right _ hit))
  rw [ite_eq_right eq,ite_eq_right eq] at endRun
  rw [pick,ite_eq_right eq,reuseState base s i source eq] at read
  have store := Fill.store cpu hc access (s := checked base s i old source) dyn (reusePC src) (reuseRow src)
    10 12 56 (identity old source) (congrArg (·+56) h.cursor) rfl (slots h)
      (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ endRun
  cases src <;>
    exact read.append (Replay.Program.embedTransition (store.append finish)
      (fun _ hit => List.mem_append_left _ hit))

end M0.Runtime.Kspace.Pool.Divide.Identity
