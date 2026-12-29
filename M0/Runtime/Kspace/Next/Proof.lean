import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Push the page-table and allocator frames, dispatch through the
frame allocator object and select the CPU-local cache for a page-sized
request. All loads here are from the live read-only memory. -/
namespace M0.Runtime.Kspace.Next
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open FrameAllocator.Feed (dataPtr tablePtr)
open PadIntegral (Read core adjust load move branch)

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

def tableMem (s : State) := install s.mem (assignments (tableRegs s.regs) tableSave)
def atCsr (img : Image) (s : State) : State :=
  ⟨(allocRegs (dataPtr img) (tablePtr img) s.regs).set 8 4096,install s.mem (spills s.regs)⟩

def result (img : Image) (r : RegMap) :=
  let q := (((allocRegs (dataPtr img) (tablePtr img) r).set 8 4096).set 9 0).set 10 4096
  let q := ((q.set 18 (r.get 3)).set 10 (PcRel.upper (rv_next% locatePC [1]) KA.cpuLocal)).set 12 (PcRel.upper (rv_next% locatePC [2]) cacheSlot)
  let q := ((q.set 10 KA.cpuLocal).set 12 cacheSlot).set 12 (cacheSlot-KA.cpuLocal)
  q.set 18 (cache r)

def tableOps : List Instruction :=
  ⟨newTable,(rv_next% newTable [1]),.core (.simple (.addi 2 2 0xf90))⟩ :: storeOps (rv_next% newTable [1]) tableSave
def callOps : List Instruction := rv_ops% dispatch
def allocOps : List Instruction :=
  ⟨allocator,(rv_next% allocator [1]),.core (.simple (.addi 2 2 0xfd0))⟩ ::
    (storeOps (rv_next% allocator [1]) allocSave ++ [⟨(rv_next% allocator [6]),csrPC,.core (.simple (.add 8 0 12))⟩])
def afterOps : List Instruction := rv_ops% after

variable {s : State} {img : Image}

private theorem saveTable (h : Ready s img) :
    Early.run entry s (caller ++ prologue) imageBank =
      some (dispatchPC,⟨tableRegs s.regs,tableMem s⟩) := by
  have first : Early.run entry s caller imageBank =
      some (newTable,⟨(s.regs.set 1 (PcRel.upper entry newTable)).set 1 (rv_next% entry [2]),s.mem⟩) := by kernel_rfl
  rw [RegMap.set_set_same] at first
  have ok := StackStores.ready (assignments (tableRegs s.regs) tableSave) h.space
  apply run_chain first
  apply Instruction.link (ops := tableOps) (by kernel_rfl)
  change Instruction.execute imageBank newTable _ (_ :: (storeOps (rv_next% newTable [1]) tableSave)) = _
  rw [← List.append_nil (storeOps (rv_next% newTable [1]) tableSave)]
  erw [adjust tableSP (by exact congrArg (· + (-112)) h.sp),push ok]
  kernel_rfl

private theorem dispatchRun (h : Ready s img) :
    Early.run dispatchPC ⟨tableRegs s.regs,tableMem s⟩ dispatch imageBank =
      some (allocator,⟨called (dataPtr img) (tablePtr img) s.regs,tableMem s⟩) := by
  have wrote := StackStores.footprint s.mem (assignments (tableRegs s.regs) tableSave)
    (physical tableSP) 112
  have ro : ReadOnly img (tableMem s) := keepReadOnly wrote h.ro
  have object : Read imageBank (tableMem s) KA.frameAllocatorRef 8 (dataPtr img) :=
    ⟨by decide +kernel,ro h.data.object⟩
  have vt : Read imageBank (tableMem s) (KA.frameAllocatorRef+8) 8 (tablePtr img) :=
    ⟨by decide +kernel,ro h.data.vtable⟩
  have slot : Read imageBank (tableMem s) (tablePtr img + 0x18) 8 allocator :=
    ⟨h.data.legal,h.data.slot.word ro⟩
  apply Instruction.link (ops := callOps) (by kernel_rfl)
  unfold callOps
  erw [core 10 (PcRel.upper dispatchPC KA.frameAllocatorRef),core 10 KA.frameAllocatorRef,
    load (op := .ld) vt (by kernel_rfl),load (op := .ld) object (by kernel_rfl),
    load (op := .ld) slot (by kernel_rfl),core 11 4096,core 12 4096]
  kernel_rfl

theorem firstRun (h : Ready s img) : Early.run entry s before imageBank = some (csrPC,atCsr img s) := by
  have stores := StackStores.ready (spills s.regs) h.space
  rw [spills_eq (dataPtr img) (tablePtr img)] at stores
  have ok := (CanStore.split (us := assignments (tableRegs s.regs) tableSave)
    (vs := assignments (allocRegs (dataPtr img) (tablePtr img) s.regs) allocSave) stores).2
  apply run_chain (run_chain (saveTable h) (dispatchRun h))
  apply Instruction.link (ops := allocOps) (by kernel_rfl)
  unfold allocOps
  erw [adjust allocSP (by kernel_rfl),push ok]
  rw [atCsr,spills_eq (dataPtr img) (tablePtr img),install_append]
  kernel_rfl

theorem afterRun (img : Image) (s : State) :
    Early.run testPC ((atCsr img s).set 9 0) after imageBank =
      some (exitPC,⟨result img s.regs,install s.mem (spills s.regs)⟩) := by
  apply Instruction.link (ops := afterOps) (by kernel_rfl)
  unfold afterOps
  erw [core 10 4096,branch (dest := locatePC) true (by decide +kernel) (by kernel_rfl)
      (by kernel_rfl),move (s.regs.get 3),core 10 (PcRel.upper (rv_next% locatePC [1]) KA.cpuLocal),
    core 12 (PcRel.upper (rv_next% locatePC [2]) cacheSlot),core 10 KA.cpuLocal,core 12 cacheSlot,
    Steps.sub (cacheSlot-KA.cpuLocal),Segment.add (cache s.regs)]
  kernel_rfl

theorem post (h : Ready s img) : Post s ⟨result img s.regs,install s.mem (spills s.regs)⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,StackStores.footprint _ _ _ _⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨a,b,c,d,e,f,g,i,j⟩ := hk
    simp only [result,allocRegs,called,tableRegs,RegMap.get,RegMap.set,ite_eq_right a,
      ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right f,
      ite_eq_right g,ite_eq_right i,ite_eq_right j]
  · apply saved (StackStores.ready (spills s.regs) h.space)
    change ((tableSave.map (fun x => tableSP + x.2.signExtend 64)) ++
      allocSave.map (fun x => allocSP + x.2.signExtend 64)).Pairwise disjoint
    decide +kernel

end M0.Runtime.Kspace.Next
