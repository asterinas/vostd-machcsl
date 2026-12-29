import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.ListId.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.AtomicAccess
import MachCSL.WpMappedMemAmo

/-! The counter increments by one and the old ID is checked against
the largest usable positive value before entering the list. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata
open PadIntegral (core branch)
open Report (Word)
open Iris Iris.BI

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable {s : State} {id : PAddr}

def prepared (q : Phase) (s : State) :=
  ((s.set 12 (PcRel.upper (entry q) address)).set 12 address).set 13 1

def updated (s : State) (id : PAddr) : State :=
  ⟨s.regs.set 12 id,put counter 8 (id+1) s.mem⟩

def result (q : Phase) (s : State) (id : PAddr) :=
  ((updated (prepared q s) id).set 13 (-3)).set 13 bound

theorem setupRun (q : Phase) (s : State) :
    Early.run (entry q) s (setup q) imageBank = some (amoPC q,prepared q s) := by
  cases q <;> kernel_rfl

theorem increment [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (q : Phase) (ptr : s.regs.get 12 = address) (one : s.regs.get 13 = 1)
    (word : Word s.mem counter 8 id) :
    Binary.path phys K cpu cfg (amoPC q) (s.own cpu) [(amoPC q,amo q)] (checkPC q)
      ((updated s id).own cpu) := by
  have step := execSpecF_amoMapped cpu cfg false KA.rootPPN hc.hok K access.token
    (amoPC q) ((amo q).npc (amoPC q)) .AMOADD rfl false 12 12 13 s.regs 8 (.inr rfl) counter id
    (by rw [ptr]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ptr]; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) (by decide +kernel))
  have op : (amo q).op.ast = .AMO (.AMOADD,false,false,.Regidx 13,.Regidx 12,(8 : Nat),.Regidx 12) := by
    cases q <;> rfl
  have npc : (amo q).npc (amoPC q) = checkPC q := by cases q <;> decide +kernel
  rw [one,← op,npc,show umoNew .AMOADD (BitVec.setWidth (8*8) (1 : PAddr)) id = id+1 from
    BitVec.add_comm 1 id] at step
  apply M0.Runtime.Atomic.Update.liftWord (write_ok word (id+1))
  refine access.step (i := amo q) hc ?_ (Binary.done cpu _ _ _)
    ((show CodeRange (amoPC q) 4 by cases q <;> decide +kernel).start (by decide))
  rw [npc]
  rw [show BitVec.signExtend 64 id = id by simp] at step
  exact step

theorem checkRun (q : Phase) (s : State) (safe : id.toNat < 2^63-1) :
    Early.run (checkPC q) (updated (prepared q s) id) (check q) imageBank =
      some (exitPC q,result q s id) := by
  have cmp : bcond .BLTU bound id = false := by
    simp only [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not]
    change ¬bound.toNat < id.toNat
    have hi : bound.toNat = 2^63-2 := by decide +kernel
    omega
  apply Instruction.link (ops :=
    [⟨checkPC q,checkPC q+2,.core (.simple (.addi 13 0 0xffd))⟩,
     ⟨checkPC q+2,checkPC q+4,.core (.simple (.srli 13 13 1))⟩,
     ⟨checkPC q+4,exitPC q,.core (.simple (.branch .BLTU 13 12 (failOff q)))⟩])
    (by cases q <;> kernel_rfl)
  erw [core 13 (-3),Borrow.Segment.shr bound (by change ((-3 : PAddr) >>> 1) = bound; decide +kernel),
    branch (dest := checkPC q+4+(failOff q).signExtend 64) false
      (by cases q <;> decide +kernel) (by exact cmp) rfl]
  rfl

theorem postOf (q : Phase) (word : Word s.mem counter 8 id) : Post s (result q s id) id := by
  refine ⟨rfl,?_,same ⟨_,word⟩ (id+1),Writes.store _ _ _ _⟩
  intro i ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [result,updated,prepared,State.set,RegMap.get,
    RegMap.set_other _ _ _ _ ok.1,RegMap.set_other _ _ _ _ ok.2]

end M0.Runtime.FrameAllocator.ListId
