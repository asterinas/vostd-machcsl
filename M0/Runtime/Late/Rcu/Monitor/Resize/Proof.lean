import M0.Runtime.Late.Rcu.Monitor.Resize.Spec

/-! Memory effects of moving the four-word inline representation.
The placement of the stack can vary anywhere in the kernel window. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp x y : PAddr}

theorem before {a b : PAddr} {m : Memory} {d : PAddr}
    (w : Writable m a) (delta : b = a + d) (lo : 8 ≤ d.toNat) (hi : d.toNat ≤ 24) :
    apart (phys b) 8 (phys a) 8 := by
  have eq : phys b = phys a + d := by
    rw [delta,phys,phys,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
      BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm d]
  have limit : (phys a).toNat + 8 ≤ 0x80400000 := w.ram.2
  right
  rw [eq,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

theorem effects (s : State) (sp x y : PAddr) :
    Writes s.mem (w0 s sp x y).mem (phys (cell sp 120)) 8 ∧
    Writes (w0 s sp x y).mem (w1 s sp x y).mem (phys (cell sp 128)) 8 ∧
    Writes (w1 s sp x y).mem (w2 s sp x y).mem (phys (cell sp 136)) 8 ∧
    Writes (w2 s sp x y).mem (w3 s sp x y).mem (phys (cell sp 144)) 8 :=
  ⟨Writes.store _ _ _ 0,Writes.store _ _ _ x,Writes.store _ _ _ y,Writes.store _ _ _ 0⟩

theorem Ready.post (h : Ready s sp x y) : Post s (result s sp x y) sp x y := by
  obtain ⟨a,b,c,d⟩ := effects s sp x y
  have wa := h.slots 120 (by decide)
  have wb := afterWrite a (h.slots 128 (by decide))
  have wc := afterWrite b (afterWrite a (h.slots 136 (by decide)))
  have wd := afterWrite c (afterWrite b (afterWrite a (h.slots 144 (by decide))))
  refine ⟨h.stack,rfl,rfl,rfl,rfl,?_,?_,?_,Allocation.same wd.word 0,
    a.toShape.trans (b.toShape.trans (c.toShape.trans d.toShape))⟩
  · refine d.keep (c.keep (b.keep (Allocation.same wa.word 0) ?_) ?_) ?_
    · exact before (d := 8) wa (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)
    · exact before (d := 16) wa (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)
    exact before (d := 24) wa (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)
  · refine d.keep (c.keep (Allocation.same wb.word x) ?_) ?_
    · exact before (d := 8) wb (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)
    exact before (d := 16) wb (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)
  exact d.keep (Allocation.same wc.word y)
    (before (d := 8) wc (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide))

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem load64 [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (pc : PAddr) (i : Binary.Row) (rd : Binary.Reg) (off : BitVec 12)
    (va v : PAddr) (h : Writable s.mem va) (word : Report.Word s.mem (phys va) 8 v)
    (ast : i.op.ast = .LOAD (off,.Regidx 2,.Regidx rd,false,8)) (nz : rd ≠ 0)
    (eq : s.regs.get 2 + off.signExtend 64 = va) :
    Retires (GF := GF) cpu c i.op.ast pc (i.npc pc) (i.npc pc) s (s.set rd v) K := by
  have op := execSpecF_ldMapped cpu c false root hc.hok K a.token pc (i.npc pc)
    off rd 2 nz s.regs (phys va) (.own 1) v (by rw [eq]; exact h.aligned)
    (BootWindow.ram h.ram) h.offset (by rw [eq]; exact a.read _ h.inImage)
  have mem := Early.access_own (GF := GF) (m := s.mem) (m' := s.mem)
    (a := phys va) (n := 8) (w := v) (v := none) word
  rw [ast]
  exact op.memAccess mem

theorem pointer (h : Ready s sp x y) :
    Retires (GF := GF) cpu c addressOp.op.ast addressPC (addressOp.npc addressPC)
      argPC (w3 s sp x y) (addr s sp x y) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) c addressPC argPC 120 10 2 (by decide) (w3 s sp x y).regs
  rw [show (w3 s sp x y).regs.get 2 = sp from h.stack] at op
  rw [show addressOp.op.ast = .ITYPE (120,.Regidx 2,.Regidx 10,.ADDI) by rfl]
  exact (op.frame (owns (w3 s sp x y).mem)).frameL K

theorem capacity (s : State) (sp x y : PAddr) :
    Retires (GF := GF) cpu c argOp.op.ast argPC (argOp.npc argPC)
      zeroPC (addr s sp x y) (sizeArg s sp x y) K := by
  have op := execSpecF_add (GF := GF) cpu (.own 1) c argPC zeroPC 11 0 9
    (by decide) (addr s sp x y).regs
  rw [show (addr s sp x y).regs.get 0 = 0#64 by rfl,BitVec.zero_add] at op
  rw [show argOp.op.ast = .RTYPE (.Regidx 9,.Regidx 0,.Regidx 11,.ADD) by rfl]
  exact (op.frame (owns (addr s sp x y).mem)).frameL K

theorem fill (s : State) (sp x y : PAddr) :
    Retires (GF := GF) cpu c zeroOp.op.ast zeroPC (zeroOp.npc zeroPC)
      callPC (sizeArg s sp x y) (fillArg s sp x y) K := by
  rw [show zeroOp.op.ast = .ITYPE (0,.Regidx 0,.Regidx 12,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c zeroPC callPC 0 12 0 (by decide)
    (sizeArg s sp x y).regs).frame (owns (sizeArg s sp x y).mem)).frameL K

end M0.Runtime.Late.Rcu.Monitor.Resize
