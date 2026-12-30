import M0.Runtime.Metadata.Borrow.Captured.Spare

/-! Recover the free bytes omitted by the two cursor ranges. The
static program, stack and CPU-local allocations are below the start
of the AP area. The two DTB reads remove its actual bytes. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Geometry Pools Metadata.Borrow.Captured

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

private theorem staticFree {p : Nat} (above : Tail.apPA.toNat ≤ p) : tailStatic.free p :=
  tailStatic.sound (Tail.freeAP (p+1)) p above (by omega)

private theorem pass {p : Nat} {r t : FreeRAM} (step : r.free p → t.free p) :
    (Tail.takeData (afterFind r)).free p → (Tail.takeData (afterFind t)).free p := by
  rintro ⟨⟨⟨⟨⟨⟨⟨old,rows⟩,stack⟩,chosen⟩,slots⟩,constants⟩,find⟩,data⟩
  exact ⟨⟨⟨⟨⟨⟨⟨step old,rows⟩,stack⟩,chosen⟩,slots⟩,constants⟩,find⟩,data⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)

private theorem beforeFree {p : Nat} (above : Tail.apPA.toNat ≤ p)
    (away : p < i.config.dtbStart ∨ i.config.dtbStart + i.config.dtbBytes ≤ p) :
    (beforeCopies pa dt).free p := by
  have start : i.config.dtbStart = pa.toNat :=
    i.supported.valid.dtb_toNat.symm.trans (congrArg BitVec.toNat i.address)
  rw [start] at away
  change p < pa.toNat ∨ pa.toNat + dt.size ≤ p at away
  have len : 40 ≤ dt.size := i.supported.valid.header
  have ram : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at ram
  have limit := Nat.lt_of_le_of_lt ram.2 i.supported.valid.top
  have offset : (pa + 40).toNat = pa.toNat + 40 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by change pa.toNat + 40 < _; omega)]
    rfl
  apply pass (r := parserRAM.takeSbi.takeParser) _ (staticFree above)
  intro old
  exact ⟨⟨old,by omega⟩,by omega⟩

theorem descriptorSpare {img : Image} {program : Replay.Program}
    (geo : Suitable i.config) (code : ProgramCode img program) :
    Spare i.config (Cursors.afterMetadata i.config) (i.afterDescriptorsFor program) := by
  have start : (Cursors.initial i.config).low.tail.toNat = metaStart i.config :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (geo.room i.supported.valid).low (by decide))
  have prior : Spare i.config (Cursors.initial i.config) (i.tailPool.takeRows program.rows) := by
    refine ⟨Nat.le_refl _,?_⟩
    intro p lo dt _
    rw [start,← Tail.apEnd] at lo
    have above := Nat.le_trans (Nat.le_add_right _ _) lo
    refine ⟨⟨i.beforeFree above dt,Or.inr lo⟩,?_⟩
    intro pc mem
    have before := of_decide_eq_true (List.all_eq_true.mp code.below pc mem)
    exact Or.inr (Nat.le_trans before (Nat.le_trans Tail.above above))
  have hit := i.descriptorStep geo
  have step := prior.step (n := FrameMeta.bytesFor i.config.ram)
    (a := (selectedCursor i.config).tail) (by rw [hit])
  rw [hit] at step
  exact step

end M0.Runtime.Input
