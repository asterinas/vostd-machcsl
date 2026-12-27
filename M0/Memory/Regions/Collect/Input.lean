import M0.Memory.Regions.Reserved.Frame
import M0.Memory.Regions.Collect.Data

/-! The kernel range is translated using the offset stored by the Bare
prefix. The caller must supply the exact resource for that word. -/
namespace M0.Regions.Collect
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

def table := Reserved.table ++ Sites.all
def extraRows := code Sites.all.flatten
def program := replay table indices

def projectRO (ro : Bytes) := roNames.overlay (roTable.overlay ro)
def projectDT (dt : Bytes) := dtStrings.overlay (dtStruct.overlay dt)

def inputOK (ro dt : Bytes) : Bool :=
  roTable.matchesBytes ro && roNames.matchesBytes ro &&
    dtStruct.matchesBytes dt && dtStrings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt := by
  simp only [inputOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

def offsetSlot : Span :=
  ⟨KA.highPA KA.loadedOffset, 8, nthByte (n := 8) KA.linked.offset⟩

def shared (ro dt : Bytes) := offsetSlot :: sharedMem ro dt

def mem (lo dst gap src ro dt : Bytes) : Memory :=
  ⟨deep, 0x6d18, lo⟩ :: ⟨phys destination, 0x3000, dst⟩ ::
    ⟨Search.gapPA, 0xf0, gap⟩ :: ⟨phys source, 0x3000, src⟩ :: shared ro dt

def ramRecord (dst : Bytes) :=
  write (write (write dst 0 8 M0.bootConfig.base) 8 8 M0.bootConfig.bytes) 16 1 8

def start (r : RegMap) (lo dst gap src ro dt : Bytes) : State :=
  ⟨Reserved.update r Reserved.live, mem (write lo 0x6d10 8 dtb) (ramRecord dst)
    (write (write gap 0 8 1) 0x40 8 0) src (projectRO ro) (projectDT dt)⟩

theorem sameByte (xs : Bytes) {off : Nat} {v : BitVec 8} (h : xs off = v) :
    write xs off 1 v = xs := by
  have hv : read xs off 1 = v := by simp [Early.read, h]
  rw [← hv, write_same]

theorem start_eq (r : RegMap) (lo dst gap src ro dt : Bytes) (hr : Dram.recorded r lo dst gap)
    (hz : read gap 0x40 8 = 0) (hd : inputOK ro dt = true) :
    start r lo dst gap src ro dt = ⟨r, mem lo dst gap src ro dt⟩ := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, hl, hg, hx, hy, ht⟩ := hr
  have hs := (Reserved.live_iff r).mpr ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, trivial⟩
  obtain ⟨ho, hu⟩ := project_eq ro dt hd
  rw [start, Reserved.update_eq _ _ hs, Dram.unchanged _ hl, ramRecord, Dram.unchanged _ hx,
    Dram.unchanged _ hy, sameByte _ ht, Dram.unchanged _ hg, Dram.unchanged _ hz, ho, hu]

end M0.Regions.Collect
