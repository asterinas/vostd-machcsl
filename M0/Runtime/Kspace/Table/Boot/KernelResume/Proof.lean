import M0.Runtime.Kspace.Table.Boot.KernelResume.Spec

/-! Read back the published root under the acquire fence, select the
initialized branch and prepare the reference count increment. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {s t : State} {sp value : PAddr}

def called (s : State) : State :=
  (s.set 1 (PcRel.upper entry KA.activateKernelTable)).set 1 backPC

def saved (s : State) (sp : PAddr) : State :=
  ⟨(called s).regs.set 2 (frame sp),put (physical (slot sp)) 8 backPC s.mem⟩

def checked (s : State) (sp : PAddr) : State :=
  let t := ((saved s sp).set 10 (PcRel.upper probePC tableVA)).set 10 tableVA
  (t.set 11 2).set 12 2

def result (s : State) (sp value : PAddr) : State :=
  (((checked s sp).set 10 value).set 12 (value+40)).set 11 1

theorem retRun (ra : s.regs.get 1 = Kspace.Record.returnPC) :
    Early.run retPC s ret imageBank = some (entry,s) := by
  apply Instruction.link (ops := rv_ops% ret) (by kernel_rfl)
  erw [PadIntegral.jump (dest := entry)
    (by change jumpPc (s.regs.get 1) = _; rw [ra]; decide +kernel)]

theorem callRun (s : State) :
    Early.run entry s call imageBank = some (KA.activateKernelTable,called s) := by kernel_rfl

theorem saveRun (h : Ready s sp value) :
    Early.run KA.activateKernelTable (called s) save imageBank = some (probePC,saved s sp) := by
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [PadIntegral.adjust (k := -48) (frame sp) (by exact congrArg (·+(-48)) h.stack),
    Segment.store (op := .sd) (va := slot sp) h.fits.1 h.room backPC]
  rfl

theorem fields (h : Ready s sp value) : Fields (saved s sp).mem value := by
  have edit := Writes.store s.mem (physical (slot sp)) 8 backPC
  have below := Nat.le_trans h.fits.2 (by decide +kernel : initRoPA.toNat ≤ tablePA.toNat)
  exact ⟨edit.keep h.data (.inl below),
    edit.keep h.flag (.inl (by rw [KernelOnce.location.offset]; omega))⟩

theorem probeRun (h : Ready s sp value) :
    Early.run probePC (saved s sp) probe imageBank = some (readPC,checked s sp) := by
  have status : Read imageBank (saved s sp).mem (tableVA+8) 1 2 := by
    refine ⟨KernelOnce.location.flag,?_⟩
    rw [KernelOnce.location.status]
    exact (fields h).flag
  have addr : PcRel.upper probePC tableVA + (PcRel.lo12 probePC tableVA).signExtend 64 =
      tableVA := by decide +kernel
  apply Instruction.link (ops := rv_ops% probe) (by kernel_rfl)
  erw [PadIntegral.core 10 (PcRel.upper probePC tableVA),Steps.addi tableVA (by exact addr),
    PadIntegral.load (op := .lb) status,PadIntegral.literal 2]
  kernel_rfl

theorem loadRun (h : Ready s sp value) :
    Early.run readPC (checked s sp) load imageBank = some (refPC,result s sp value) := by
  have ptr : Read imageBank (checked s sp).mem tableVA 8 value := by
    refine ⟨KernelOnce.location.data,?_⟩
    rw [KernelOnce.location.translated]
    exact (fields h).data
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) ptr (by kernel_rfl),
    Steps.addi (value+40),PadIntegral.literal 1]
  rfl

theorem execute (h : Ready s sp value) :
    Early.run entry s sites imageBank = some (refPC,result s sp value) :=
  Early.run_chain (Early.run_chain (Early.run_chain (callRun s) (saveRun h))
    (probeRun h)) (loadRun h)

theorem post (h : Ready s sp value) : Post s (result s sp value) sp value := by
  refine ⟨fields h,rfl,⟨h.fits.1,same h.room backPC⟩,rfl,rfl,rfl,Writes.store _ _ _ _,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨i,j,a,b,c⟩ := hk
  simp only [result,checked,saved,called,State.set,RegMap.get,RegMap.set,
    ite_eq_right i,ite_eq_right j,ite_eq_right a,ite_eq_right b,ite_eq_right c]


end M0.Runtime.Kspace.Table.Boot.KernelResume
