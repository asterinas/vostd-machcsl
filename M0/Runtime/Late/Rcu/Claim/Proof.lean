import M0.Runtime.Late.Rcu.Claim.Spec

/-! Reserve a word through the active translation and inspect the low byte. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {va : PAddr} {v : BitVec 32}

theorem reserve [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Probe.Access cpu c K) (h : Ready s va v) :
    Retires cpu c lr.op.ast lrPC (lr.npc lrPC) extractPC s (loaded s v) K := by
  have op := execSpecF_lr_aqMapped cpu c false root hc.hok K a.token lrPC extractPC
    13 11 (by decide) s.regs 4 (Or.inl rfl) (phys va) v (by rw [h.addr]; exact h.aligned)
    (BootWindow.ram h.ram) h.offset (by rw [h.addr]; exact a.read _ h.data)
  have mem := Early.access_own (GF := GF) (m := s.mem) (m' := s.mem)
    (a := phys va) (n := 4) (w := v) (v := none) h.word
  rw [show lr.op.ast = .LOADRES (true,false,.Regidx 11,4,.Regidx 13) by rfl]
  exact op.memAccess mem

theorem getStatus (h : Ready s va v) :
    Retires (GF := GF) cpu c extract.op.ast extractPC (extract.npc extractPC)
      testPC (loaded s v) (checked s v) K := by
  have op := execSpecF_and (GF := GF) cpu (.own 1) c extractPC testPC
    14 13 10 (by decide) (loaded s v).regs
  rw [show (loaded s v).regs.get 10 = 255 from h.mask] at op
  rw [show extract.op.ast = .RTYPE (.Regidx 10,.Regidx 13,.Regidx 14,.AND) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem branch (s : State) (v : BitVec 32) :
    Retires (GF := GF) cpu c test.op.ast testPC (test.npc testPC)
      (destination v) (checked s v) (checked s v) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c testPC deltaPC
    16 14 0 (by decide) .BNE (checked s v).regs (by decide +kernel)
  have target : (if bcond .BNE ((checked s v).regs.get 14) ((checked s v).regs.get 0)
      then testPC + (16 : BitVec 13).signExtend 64 else deltaPC) = destination v := by
    change (if bcond .BNE (low v) 0 then exitPC else deltaPC) = _
    simp [bcond,destination]
  rw [target] at op
  rw [show test.op.ast = .BTYPE (16,.Regidx 0,.Regidx 14,.BNE) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem difference (h : Ready s va v) :
    Retires (GF := GF) cpu c delta.op.ast deltaPC (delta.npc deltaPC)
      selectPC (checked s v) (changed s v) K := by
  have op := execSpecF_xor (GF := GF) cpu (.own 1) c deltaPC selectPC
    14 13 12 (by decide) (checked s v).regs
  rw [show (checked s v).regs.get 12 = 1 from h.one] at op
  rw [show delta.op.ast = .RTYPE (.Regidx 12,.Regidx 13,.Regidx 14,.XOR) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem limitBits (h : Ready s va v) :
    Retires (GF := GF) cpu c selectBits.op.ast selectPC (selectBits.npc selectPC)
      mergePC (changed s v) (selected s v) K := by
  have op := execSpecF_and (GF := GF) cpu (.own 1) c selectPC mergePC
    14 14 10 (by decide) (changed s v).regs
  rw [show (changed s v).regs.get 10 = 255 from h.mask] at op
  rw [show selectBits.op.ast = .RTYPE (.Regidx 10,.Regidx 14,.Regidx 14,.AND) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem combine (s : State) (v : BitVec 32) :
    Retires (GF := GF) cpu c merge.op.ast mergePC (merge.npc mergePC)
      scPC (selected s v) (preparedWord s v) K := by
  rw [show merge.op.ast = .RTYPE (.Regidx 13,.Regidx 14,.Regidx 14,.XOR) by rfl]
  exact ((execSpecF_xor cpu (.own 1) c mergePC scPC 14 14 13 (by decide)
    (selected s v).regs).frame (owns s.mem)).frameL K

end M0.Runtime.Late.Rcu.Claim
