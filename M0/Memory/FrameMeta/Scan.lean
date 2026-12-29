import M0.Layout.DecodedAddress
import M0.Memory.FrameMeta.Sizing
import M0.Memory.Regions.Normalize.Visited
import M0.Memory.FrameMeta.Sites
import M0.Memory.FrameMeta.Lock
import M0.Memory.Allocator.Input
import M0.Runtime.Init.Logger.Setup
import M0.Runtime.Init.KernelInit.Live

/-! Compute both ends of the physical range tracked by frame metadata.
The log call is taken with the level set during logger initialization.
The fallback path reads the uninitialized custom logger flag in BSS
and the initialized serial port before reading sstatus. -/
namespace M0.FrameMeta
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Early
open M0.Rust.PostFdt M0.Regions.Normalize M0.KernelInit

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def program := replay Sites.all Sites.indices
def scanRows := code Sites.all.flatten
def metaSP := KernelInit.linked.second - 0x160
def logSP := metaSP - 0x70
def resumePC := rv_pc% KA.frameMeta [108]

theorem counts : scanRows.length = 203 ∧ program.length = 263 := by decide +kernel

theorem visited : ∀ x ∈ scanRows, x ∈ code program :=
  Regions.Normalize.visited Sites.all Sites.indices (by decide +kernel)

def tail (vs ro dt : Bytes) : Memory :=
  ⟨KA.highPA KA.earlyInfo, Copy.infoSize, vs⟩ ::
  ⟨earlyPA, 4, Publish.bytes 2⟩ ::
  ⟨Logger.customPA, 1, fun _ => 0⟩ ::
  ⟨Rust.serialPA, 4, Publish.bytes 2⟩ :: Logger.levels ro dt

/-- Anonymous read-only arguments of the range log and its formatter. -/
def rangeMessage := rv_addr% KA.initSnapshot [(rv_pc% KA.frameMeta [88]), (rv_pc% KA.frameMeta [89])]
def rangeTarget := rv_addr% KA.initSnapshot [(rv_pc% KA.frameMeta [91]), (rv_pc% KA.frameMeta [96])]
def rangeFile := rv_addr% KA.initSnapshot [(rv_pc% KA.frameMeta [98]), (rv_pc% KA.frameMeta [99])]
def logWriter := rv_addr% KA.initSnapshot [(rv_pc% KA.writeLog [68]), (rv_pc% KA.writeLog [70])]
def logFormat := rv_addr% KA.initSnapshot [(rv_pc% KA.writeLog [69]), (rv_pc% KA.writeLog [71])]

/-- Preserve the three (argument, formatter) pairs and their backing
values. Each pointer is relative to the corresponding stack or symbol.
Unwritten padding and the caller's other saved registers stay arbitrary. -/
def formatRecord (xs : Bytes) : Bool :=
  xs 0x2f0f == 6 &&
  Cpus.present xs 0x2f10 [1, 0, metaSP + 0x68,
    logSP + 0xf, KA.fmtLevel,
    logSP + 0x10, KA.fmtName,
    logSP + 0x20, KA.fmtArgs] &&
  Cpus.present xs 0x2fa8 [metaSP, KA.fmtRange] &&
  Cpus.present xs 0x2fc8 [1, 0, rangeMessage,
    metaSP + 0x38, rangeTarget, 0x15,
    rangeFile, 0x38] &&
  checkWord (read xs 0x3008 4) 0x1d0 && xs 0x300c == 6

/-- Offsets from the bottom of the owned boot stack. The caller's
range is kept across the nested log call, along with both return PCs. -/
def checkFor (b : BootConfig) (r : RegMap) (xs : Bytes) :=
  checkWord (r.get 1) resumePC && checkWord (r.get 2) logSP &&
  checkWord (r.get 8) KA.serialPort && checkWord (r.get 10) 2 &&
  checkWord (r.get 18) b.limit &&
  checkWord (read xs 0x2f68 8) resumePC &&
  checkWord (read xs 0x2f70 8) (trackedStart b) &&
  checkWord (read xs 0x2f78 8) b.limit &&
  checkWord (read xs 0x2f80 8) (trackedStart b) &&
  checkWord (read xs 0x30c8 8) (rv_pc% KA.ostdInit [69]) && formatRecord xs

def check := checkFor bootConfig

/-- The finite execution obligation for a particular table. It is
independent of padding, untouched registers and the caller's memory. -/
def ScanOK (b : BootConfig) (rs : List Region) : Prop :=
  ∀ (r : RegMap) (xs vs ro dt : Bytes),
    observe KA.frameMeta
      ⟨(r.set 1 (rv_pc% KA.ostdInit [69])).set 2 KernelInit.linked.second,
        work xs (tail (Allocator.seedFor rs vs) ro dt)⟩ program csrPC
      (observeFrame (checkFor b)) = some (tail (Allocator.seedFor rs vs) ro dt)

theorem ScanOK.certificate {b : BootConfig} {rs : List Region} (ok : ScanOK b rs)
    (r : RegMap) (xs vs ro dt : Bytes) (ha : r.get 1 = (rv_pc% KA.ostdInit [69]))
    (hs : r.get 2 = KernelInit.linked.second) (hg : bootGP r) (hv : encodes (slice vs 0x38) rs) :
    observe KA.frameMeta ⟨r, work xs (tail vs ro dt)⟩ program csrPC
      (observeFrame (withReg 3 (fun v => v == KA.cpuLocal) (checkFor b))) = some (tail vs ro dt) := by
  refine observe_live (keeps_replay (table := Sites.all) (by decide +kernel) Sites.indices)
    (show (r.get 3 == KA.cpuLocal) = true from beq_iff_eq.mpr hg) ?_
  have h := ok r xs vs ro dt
  rw [set_known r _ _ ha, set_known r _ _ hs, Allocator.seedFor_eq rs vs hv] at h
  exact h

theorem bounds {b : BootConfig} {r : RegMap} {xs : Bytes} (h : checkFor b r xs = true) :
    read xs 0x2f70 8 = trackedStart b ∧ read xs 0x2f78 8 = b.limit ∧ read xs 0x2f80 8 = trackedStart b := by
  simp only [checkFor, Bool.and_eq_true, checkWord_eq, _root_.and_assoc] at h
  obtain ⟨_,_,_,_,_,_,lo,hi,copy,_⟩ := h
  exact ⟨lo,hi,copy⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem ScanOK.execute {b : BootConfig} {rs : List Region} (ok : ScanOK b rs)
    (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs vs ro dt : Bytes) (ha : r.get 1 = (rv_pc% KA.ostdInit [69]))
    (hs : r.get 2 = KernelInit.linked.second) (hg : bootGP r) (hv : encodes (slice vs 0x38) rs) :
    path (GF := GF) cpu c KA.frameMeta (State.own cpu ⟨r,work xs (tail vs ro dt)⟩)
      scanRows csrPC (stopped cpu (tail vs ro dt) (withReg 3 (fun v => v == KA.cpuLocal) (checkFor b))) :=
  replay_path Sites.all Sites.indices (observe_path cpu c hc _ _ _ _ _ _ _
    (ok.certificate r xs vs ro dt ha hs hg hv) (frameSound cpu _ _))

end M0.FrameMeta
