import M0.Runtime.Allocation.Compare.Proof

/-! Apply the memcmp contract at a concrete return PC. The caller
supplies a jump target and both readable prefixes. The frame stays
unchanged and no particular DTB address is required. -/
namespace M0.Runtime.Allocation.Processors.Compare
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report

theorem Scan.returnTo {b : BootConfig} {m : Memory} {r : RegMap} {n k : Nat} {z ret : PAddr}
    (h : Scan b m (r.get 10) (r.get 11) n k z) (len : r.get 12 = Ascii.idx n)
    (small : n < 2^64) (link : r.get 1 = ret) (aligned : jumpPc ret = ret := by kernel_rfl) :
    ∃ t, program.run b.ram KA.memcmp ⟨r,m⟩ (k+1) = some (ret,⟨t,m⟩) ∧
      Preserved r t ∧ t.get 10 = z := by
  obtain ⟨t,path,post⟩ := h.run len small
  rw [link,aligned] at path
  exact ⟨t,path,post⟩

end M0.Runtime.Allocation.Processors.Compare
