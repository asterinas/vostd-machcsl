import M0.Runtime.Init.Logger.Callback
import M0.Runtime.Init.Logger.Exchange
import M0.Runtime.Init.KernelInit.Stack
import M0.Runtime.Init.Publish.Release

/-! Read the completed boot object, invoke the early command-line
parser, set the log levels, and call log::set_logger. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open M0.Rust.PostFdt

def start := KA.ostdInit + 0x1a
def retPC := KA.ostdInit + 0x7a
def logPA := KA.highPA KA.logLevel
def maxPA := KA.highPA KA.maxLogLevel
def objectPA := KA.highPA KA.logObject
def object := KA.roStart + 0x78d8
def vtable := KA.roStart + 0x7890

def loadArgs : List Site := rv_sites% KA.initSnapshot [KA.ostdInit + 0x1a, KA.ostdInit + 0x38]
def setup : List Site := rv_sites% KA.initSnapshot
  [KA.ostdInit + 0x40, KA.ostdInit + 0x7a, KA.setLogger, KA.setLogger + 0xa]

def argsMem (vs : Bytes) : Memory :=
  [⟨KA.highPA KA.earlyInfo, Copy.infoSize, vs⟩, ⟨earlyPA,4,Publish.bytes 2⟩]

def observeArgs (s : State) : Option Memory :=
  if checkWord (s.regs.get 2) KernelInit.linked.second &&
     checkWord (s.regs.get 18) KA.earlyInfo then some s.mem else none

theorem load_check (r : RegMap) (vs : Bytes) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ q : RegMap, q.get 2 = KernelInit.linked.second ∧ q.get 18 = KA.earlyInfo ∧
      Early.run start ⟨r,argsMem vs⟩ loadArgs = some (callPC,⟨q,argsMem vs⟩) := by
  have h : observe start ⟨r.set 2 KernelInit.linked.second,argsMem vs⟩ loadArgs callPC
      observeArgs = some (argsMem vs) := by kernel_rfl
  rw [set_known r 2 _ hs, observe] at h
  cases he : Early.run start ⟨r,argsMem vs⟩ loadArgs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨pc,q,m⟩ := p
    simp only [he, observeArgs, checkWord_eq, Bool.and_eq_true] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    split at h
    case isFalse => contradiction
    rename_i hr
    obtain rfl := Option.some.inj h
    subst pc
    exact ⟨q,hr.1,hr.2,rfl⟩

def table : Sample := ⟨0x3368,1,1,5⟩

def work (ro dt : Bytes) : Memory :=
  ⟨logPA,1,fun _ => 0⟩ :: ⟨maxPA,8,fun _ => 0⟩ :: sharedMem ro dt

def levels (ro dt : Bytes) : Memory :=
  ⟨logPA,1,write (fun _ => 0) 0 1 8⟩ ::
  ⟨maxPA,8,write (fun _ => 0) 0 8 5⟩ :: sharedMem ro dt

def ready (r : RegMap) : RegMap :=
  let a := (((r.set 10 (afterCall + 0x36000)).set 12 (afterCall + 4 + 0x25000)).set 13 8)
  let b := ((a.set 12 (KA.roStart + 0x3360)).set 12 (KA.roStart + 0x3368)).set 10 5
  let d := ((b.set 11 (KA.ostdInit + 0x5a + 0x39000)).set 10 (KA.ostdInit + 0x62 + 0x2a000))
  let e := ((d.set 11 (KA.ostdInit + 0x66 + 0x2a000)).set 10 object).set 11 vtable
  let f := ((e.set 1 (KA.ostdInit + 0x72 + 0x18000)).set 1 retPC).set 12 (KA.setLogger + 0x21000)
  (f.set 12 KA.logState).set 14 1

theorem setup_check (r : RegMap) (ro dt : Bytes) (hr : table.matchesBytes ro = true) :
    Early.run afterCall ⟨parsed r, work ro dt⟩ setup =
      some (enterPC, ⟨ready (parsed r), levels ro dt⟩) := by
  rw [← table.overlay_eq ro hr]
  kernel_rfl

end M0.Logger
