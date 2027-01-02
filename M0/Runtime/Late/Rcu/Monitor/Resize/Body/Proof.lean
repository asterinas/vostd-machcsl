import M0.Runtime.Late.Rcu.Monitor.Resize.Body.Spec

/-! The frame stores preserve the vector capacity word. Zero selects
the inline representation, then a positive size selects extension. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize.Body
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp ptr : PAddr}

theorem linked : Spill.Linked readPC raPC saves := by
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  refine ⟨rfl,Probe.placed _,rfl,?_⟩
  rfl

theorem Ready.capacity (h : Ready s sp ptr) :
    Report.Word (saved s sp).mem (phys (capacityAt ptr)) 8 0 :=
  Spill.keep (s := pushed s sp) h.empty h.separate

theorem Ready.post (h : Ready s sp ptr) :
    let t := result s sp ptr
    t.regs.get 2 = frame sp ∧ t.regs.get 9 = capacityAt ptr ∧ t.regs.get 10 = ptr ∧
    t.regs.get 11 = s.regs.get 11 ∧ t.regs.get 12 = s.regs.get 12 ∧
    t.regs.get 13 = 0 ∧ t.regs.get 14 = 0 ∧
    Report.Word t.mem (phys (capacityAt ptr)) 8 0 :=
  ⟨rfl,rfl,h.receiver,rfl,rfl,rfl,rfl,h.capacity⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem pushFrame (s : State) (sp : PAddr) (stack : s.regs.get 2 = sp) :
    Retires (GF := GF) cpu c pushOp.op.ast pushPC (pushOp.npc pushPC) raPC s (pushed s sp) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) c pushPC raPC (-64) 2 2 (by decide) s.regs
  rw [stack] at op
  rw [show pushOp.op.ast = .ITYPE (-64,.Regidx 2,.Regidx 2,.ADDI) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem load [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Ready s sp ptr) :
    Retires (GF := GF) cpu c readOp.op.ast readPC (readOp.npc readPC) twoPC
      (saved s sp) (loaded s sp) K := by
  let va := capacityAt ptr
  have eq : (saved s sp).regs.get 10 + (24 : BitVec 12).signExtend 64 = va :=
    congrArg (· + 24) h.receiver
  have op := execSpecF_ldMapped cpu c false root hc.hok K a.token readPC twoPC
    24 13 10 (by decide) (saved s sp).regs (phys va) (.own 1) 0 (by rw [eq]; exact h.cap.aligned)
    (BootWindow.ram h.cap.ram) h.cap.offset (by rw [eq]; exact a.read _ h.cap.inImage)
  have mem := Early.access_own (GF := GF) (m := (saved s sp).mem) (m' := (saved s sp).mem)
    (a := phys va) (n := 8) (w := 0) (v := none) h.capacity
  rw [show readOp.op.ast = .LOAD (24,.Regidx 10,.Regidx 13,false,8) by rfl]
  exact op.memAccess mem

theorem two (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c twoOp.op.ast twoPC (twoOp.npc twoPC) testPC
      (loaded s sp) (bound s sp) K := by
  rw [show twoOp.op.ast = .ITYPE (2,.Regidx 0,.Regidx 14,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c twoPC testPC 2 14 0 (by decide)
    (loaded s sp).regs).frame (owns (saved s sp).mem)).frameL K

theorem inlineTest (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c testOp.op.ast testPC (testOp.npc testPC)
      movePC (bound s sp) (bound s sp) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c testPC movePC
    32 14 13 (by decide) .BLTU (bound s sp).regs (by decide +kernel)
  rw [show testOp.op.ast = .BTYPE (32,.Regidx 13,.Regidx 14,.BLTU) by rfl]
  exact (op.frame (owns (saved s sp).mem)).frameL K

theorem move (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c moveOp.op.ast movePC (moveOp.npc movePC)
      addressPC (bound s sp) (moved s sp) K := by
  rw [show moveOp.op.ast = .RTYPE (.Regidx 13,.Regidx 0,.Regidx 14,.ADD) by rfl]
  exact ((execSpecF_add cpu (.own 1) c movePC addressPC 14 0 13 (by decide)
    (bound s sp).regs).frame (owns (saved s sp).mem)).frameL K

theorem address (h : Ready s sp ptr) :
    Retires (GF := GF) cpu c addressOp.op.ast addressPC (addressOp.npc addressPC)
      comparePC (moved s sp) (result s sp ptr) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) c addressPC comparePC 24 9 10 (by decide)
    (moved s sp).regs
  rw [show (moved s sp).regs.get 10 = ptr from h.receiver] at op
  rw [show addressOp.op.ast = .ITYPE (24,.Regidx 10,.Regidx 9,.ADDI) by rfl]
  exact (op.frame (owns (saved s sp).mem)).frameL K

theorem positive (h : Ready s sp ptr) :
    Retires (GF := GF) cpu c compareOp.op.ast comparePC (compareOp.npc comparePC)
      extendPC (result s sp ptr) (result s sp ptr) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c comparePC nextPC
    32 13 11 (by decide) .BLTU (result s sp ptr).regs (by decide +kernel)
  have yes : bcond .BLTU 0 (s.regs.get 11) = true := by
    simp [bcond,BitVec.ult]
    exact h.positive
  rw [show (result s sp ptr).regs.get 13 = 0 by rfl,
    show (result s sp ptr).regs.get 11 = s.regs.get 11 by rfl,yes] at op
  rw [show compareOp.op.ast = .BTYPE (32,.Regidx 11,.Regidx 13,.BLTU) by rfl]
  exact (op.frame (owns (saved s sp).mem)).frameL K

end M0.Runtime.Late.Rcu.Monitor.Resize.Body
