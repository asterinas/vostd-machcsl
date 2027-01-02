import M0.Runtime.Late.Rcu.Monitor.Spec

/-! The unsigned CPU count rounds up to the number of 64-bit words.
A mask of at most two words needs no heap allocation at this branch. -/
namespace M0.Runtime.Late.Rcu.Monitor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp : PAddr} {n : BitVec 32}

theorem wordCount (n : BitVec 32) : (words n).toNat = (n.toNat + 63) / 64 := by
  have hn := n.isLt
  simp [words,count,BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem inlineFits (n : BitVec 32) : (words n).toNat ≤ 2 ↔ n.toNat ≤ 128 := by
  rw [wordCount]
  omega

theorem decision (n : BitVec 32) : bcond .BLTU (count n) 129 = decide (n.toNat ≤ 128) := by
  simp [bcond,BitVec.ult,count]
  omega

theorem savedWrites (s : State) (sp : PAddr) :
    Writes s.mem (savedRa s sp).mem (phys (slot sp 168)) 8 ∧
    Writes (savedRa s sp).mem (savedS0 s sp).mem (phys (slot sp 160)) 8 ∧
    Writes (savedS0 s sp).mem (savedS1 s sp).mem (phys (slot sp 152)) 8 :=
  ⟨Writes.store _ _ _ (s.regs.get 1), Writes.store _ _ _ (s.regs.get 8),
    Writes.store _ _ _ (s.regs.get 9)⟩

theorem Ready.afterSaves (h : Ready s sp n) :
    Report.Word (entered s sp).mem (phys KA.numCpus) 4 n := by
  obtain ⟨a,b,c⟩ := savedWrites s sp
  exact c.keep (b.keep (a.keep h.countWord (h.disjoint _ (by decide)))
    (h.disjoint _ (by decide))) (h.disjoint _ (by decide))

theorem afterWrite {m m' : Memory} {a va : PAddr} {k : Nat}
    (w : Writes m m' a k) (h : Writable m va) : Writable m' va :=
  { h with word := w.has h.word }

theorem Ready.writable (h : Ready s sp n) (off : BitVec 12) (hit : off ∈ [72,96]) :
    Writable (sized (entered s sp) n).mem (slot sp off) := by
  obtain ⟨a,b,c⟩ := savedWrites s sp
  exact afterWrite c (afterWrite b (afterWrite a (h.slots off (by simp_all))))

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem pushFrame (h : Ready s sp n) :
    Retires (GF := GF) cpu c entry.op.ast entryPC (entry.npc entryPC) saveRaPC s (pushed s sp) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) c entryPC saveRaPC (-176) 2 2 (by decide) s.regs
  rw [h.stack] at op
  rw [show entry.op.ast = .ITYPE (-176,.Regidx 2,.Regidx 2,.ADDI) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem moveBuffer (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c moveBuf.op.ast moveBufPC (moveBuf.npc moveBufPC)
      hiPC (savedS1 s sp) (entered s sp) K := by
  have op := execSpecF_add (GF := GF) cpu (.own 1) c moveBufPC hiPC 8 0 10
    (by decide) (savedS1 s sp).regs
  rw [show (savedS1 s sp).regs.get 0 = 0#64 by rfl,BitVec.zero_add] at op
  rw [show moveBuf.op.ast = .RTYPE (.Regidx 10,.Regidx 0,.Regidx 8,.ADD) by rfl]
  exact (op.frame (owns (savedS1 s sp).mem)).frameL K

theorem high (s : State) :
    Retires (GF := GF) cpu c hi.op.ast hiPC (hi.npc hiPC) readCountPC s (upper s) K := by
  rw [show hi.op.ast = .UTYPE (PcRel.hi20 hiPC KA.numCpus,.Regidx 10,.AUIPC) by rfl]
  exact ((execSpecF_auipc cpu (.own 1) c hiPC readCountPC (PcRel.hi20 hiPC KA.numCpus) 10
    (by decide) s.regs).frame (owns s.mem)).frameL K

theorem load [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Report.Word s.mem (phys KA.numCpus) 4 n) :
    Retires (GF := GF) cpu c readCount.op.ast readCountPC (readCount.npc readCountPC)
      roundUpPC (upper s) (loaded s n) K := by
  have eq : (upper s).regs.get 10 + (PcRel.lo12 hiPC KA.numCpus).signExtend 64 = KA.numCpus := by rfl
  have op := execSpecF_lwuMapped cpu c false root hc.hok K a.token readCountPC roundUpPC
    (PcRel.lo12 hiPC KA.numCpus) 10 10 (by decide) (upper s).regs (phys KA.numCpus) (.own 1) n
    (by rw [eq]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [eq]; exact a.read _ (by constructor <;> decide +kernel))
  have mem := Early.access_own (GF := GF) (m := s.mem) (m' := s.mem)
    (a := phys KA.numCpus) (n := 4) (w := n) (v := none) h
  rw [show readCount.op.ast = .LOAD (PcRel.lo12 hiPC KA.numCpus,.Regidx 10,.Regidx 10,true,4) by rfl]
  exact op.memAccess mem

theorem roundUpStep (s : State) (n : BitVec 32) :
    Retires (GF := GF) cpu c roundUp.op.ast roundUpPC (roundUp.npc roundUpPC)
      boundPC (loaded s n) (rounded s n) K := by
  rw [show roundUp.op.ast = .ITYPE (63,.Regidx 10,.Regidx 9,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c roundUpPC boundPC 63 9 10 (by decide)
    (loaded s n).regs).frame (owns s.mem)).frameL K

theorem boundStep (s : State) (n : BitVec 32) :
    Retires (GF := GF) cpu c bound.op.ast boundPC (bound.npc boundPC)
      shiftPC (rounded s n) (compared s n) K := by
  rw [show bound.op.ast = .ITYPE (129,.Regidx 0,.Regidx 11,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c boundPC shiftPC 129 11 0 (by decide)
    (rounded s n).regs).frame (owns s.mem)).frameL K

theorem shiftStep (s : State) (n : BitVec 32) :
    Retires (GF := GF) cpu c shift.op.ast shiftPC (shift.npc shiftPC)
      zeroFirstPC (compared s n) (sized s n) K := by
  rw [show shift.op.ast = .SHIFTIOP (6,.Regidx 9,.Regidx 9,.SRLI) by rfl]
  exact ((execSpecF_srli cpu (.own 1) c shiftPC zeroFirstPC 6 9 9 (by decide)
    (compared s n).regs).frame (owns s.mem)).frameL K

theorem branchStep (s : State) (sp : PAddr) (n : BitVec 32) :
    Retires (GF := GF) cpu c choose.op.ast choosePC (choose.npc choosePC)
      (chosenPC n) (result s sp n) (result s sp n) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c choosePC vecPC
    22 10 11 (by decide) .BLTU (result s sp n).regs (by decide +kernel)
  rw [show (result s sp n).regs.get 10 = count n by rfl,
    show (result s sp n).regs.get 11 = 129 by rfl,decision] at op
  simp only [decide_eq_true_eq] at op
  rw [show choose.op.ast = .BTYPE (22,.Regidx 11,.Regidx 10,.BLTU) by rfl]
  exact (op.frame (owns (result s sp n).mem)).frameL K

end M0.Runtime.Late.Rcu.Monitor
