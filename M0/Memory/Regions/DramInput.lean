import M0.Memory.Regions.Result
import M0.Memory.Regions.DramSchedule

/-! Inputs to the memory-tuple loop. The only DTB bytes used here are
the memory reg property and the reservation terminator. -/
namespace M0.Regions.Dram
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def rows := code Sites.all.flatten
def program := replay Sites.all indices
def endPC := KA.parse_memory_regions + 0x220

theorem counts : program.length = 336 ∧ rows.length = 267 := by decide +kernel

theorem covered : ∀ x ∈ code program, x ∈ rows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨i, replay_mem Sites.all indices hi, rfl⟩

theorem visited : ∀ x ∈ rows, x ∈ code program := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : (List.range Sites.all.length).isSublist indices = true := by decide +kernel
  refine List.mem_flatMap.mpr ⟨j, (List.isSublist_iff_sublist.mp h).subset (List.mem_range.mpr hj), ?_⟩
  rw [List.getElem?_eq_getElem hj]
  exact hm

def project (dt : Bytes) := reservations.overlay (memoryReg.overlay dt)
def inputOK (dt : Bytes) := reservations.matchesBytes dt && memoryReg.matchesBytes dt

theorem project_eq (dt : Bytes) (h : inputOK dt = true) : project dt = dt := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [project, Sample.overlay_eq _ _ h2, Sample.overlay_eq _ _ h1]

def regs (r : RegMap) : RegMap :=
  let r := ((r.set 2 frameSP).set 9 (KA.sp - 0x3148)).set 18 KA.deviceTree
  let r := ((r.set 20 (destination + 0x3000)).set 21 (KA.deviceTree - 0x20)).set 22 (frameSP + 0x3020)
  (r.set 24 destination).set 25 2

def cursor (gap : Bytes) :=
  let gap := write gap 0 8 0
  let gap := write gap 8 8 (Rust.dtbVA + 0x220)
  let gap := write gap 16 8 16
  let gap := write gap 24 8 2
  write gap 32 8 2

def mem (lo dst gap src ro dt : Bytes) : Memory :=
  ⟨deep, 0x6d18, lo⟩ :: ⟨phys destination, 0x3000, dst⟩ ::
    ⟨Search.gapPA, 0xf0, gap⟩ :: ⟨phys source, 0x3000, src⟩ :: sharedMem ro dt

def start (r : RegMap) (lo dst gap src ro dt : Bytes) : State :=
  ⟨regs r, mem (write lo 0x6d10 8 dtb) dst (cursor gap) src ro (project dt)⟩

theorem unchanged (xs : Bytes) {off : Nat} {v : Addr} (h : read xs off 8 = v) :
    write xs off 8 v = xs := by rw [← h, write_same]

theorem start_eq (r : RegMap) (lo dst gap src ro dt : Bytes) (hr : Search.iterator r gap)
    (hl : read lo 0x6d10 8 = dtb) (hd : inputOK dt = true) :
    start r lo dst gap src ro dt = ⟨r, mem lo dst gap src ro dt⟩ := by
  obtain ⟨_, h2, _, h9, h18, _, h20, h21, h22, h24, h25, a, b, c, d, e⟩ := hr
  simp only [start, regs, set_known r _ _ h2, set_known r _ _ h9, set_known r _ _ h18,
    set_known r _ _ h20, set_known r _ _ h21, set_known r _ _ h22, set_known r _ _ h24,
    set_known r _ _ h25, cursor, unchanged lo hl, unchanged gap a, unchanged gap b,
    unchanged gap c, unchanged gap d, unchanged gap e, project_eq dt hd]

end M0.Regions.Dram
