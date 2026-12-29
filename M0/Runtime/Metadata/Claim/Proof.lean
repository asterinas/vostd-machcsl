import M0.Runtime.Metadata.Claim.Loop
import M0.Runtime.Metadata.Claim.Relocate

/-! Instantiate the same LR/SC retry theorem as the zero-to-one
initializers. Here the expected value is -1 and the store uses x0. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def instanceAt (q : SegmentKind) (k : Kind) : Loop where
  pc := entryAt q k
  lr := lr k
  check := check k
  sc := sc k
  back := back k
  src := src k
  old := old k
  expected := expected k
  result := result k
  off := if k = .first then 0xa6 else 0x4c
  oldNZ := by cases k <;> decide
  tmpNZ := by cases k <;> decide
  srcOld := by cases k <;> decide
  srcTmp := by cases k <;> decide
  expectedOld := by cases k <;> decide
  expectedTmp := by cases k <;> decide
  oldTmp := by cases k <;> decide
  loadOp := by cases k <;> rfl
  storeOp := by cases k <;> rfl
  branchOp := by cases k <;> rfl
  compareOp := by cases k <;> rfl
  loadNext := by cases k <;> cases q <;> kernel_rfl
  checkNext := by cases k <;> cases q <;> kernel_rfl
  target := by cases k <;> cases q <;> decide +kernel
  aligned := by cases k <;> cases q <;> decide +kernel
  fetchStart := by cases k <;> cases q <;> decide +kernel
  fetchCheck := by cases k <;> cases q <;> decide +kernel
  fetchStore := by cases k <;> cases q <;> decide +kernel
  fetchBack := by cases k <;> cases q <;> decide +kernel

variable {k : Kind} {va pa : PAddr} {s : State}

def loopAt (q : SegmentKind) (k : Kind) := (instanceAt q k).cas

theorem compareAt (q : SegmentKind) (h : Ready k s va pa)
    (v : va.toNat % 8 = 0) (p : pa.toNat % 8 = 0) :
    (loopAt q k va pa v p).compareOK s.regs (-1) 0 :=
  (instanceAt q k).compare s.regs h.expectedValue v p

theorem machineAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (q : SegmentKind) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Access cpu cfg K) (dyn : Dynamic cpu cfg K va pa) (h : Ready k s va pa) :
    Binary.path phys K cpu cfg (entryAt q k) (s.own cpu) (rowsAt q k) (exitPCAt q k)
      ((State.mk ((s.regs.set (old k) (-1)).set (result k) 0) (put pa 8 0 s.mem)).own cpu) := by
  have path := (instanceAt q k).machine (s := s) cpu hc access dyn h.address h.expectedValue h.word
  cases k <;> cases q <;> exact path

theorem machine [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Access cpu cfg K) (dyn : Dynamic cpu cfg K va pa) (h : Ready k s va pa) :
    Binary.path phys K cpu cfg (entry k) (s.own cpu) (rows k) (exitPC k)
      ((State.mk ((s.regs.set (old k) (-1)).set (result k) 0) (put pa 8 0 s.mem)).own cpu) := by
  have step := machineAt .early cpu hc access dyn h
  cases k <;> exact step

end M0.Runtime.Metadata.Claim
