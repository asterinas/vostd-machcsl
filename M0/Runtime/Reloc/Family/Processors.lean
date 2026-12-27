import M0.Runtime.Reloc.Family.Transfer
import M0.Runtime.Reloc.Family.Resources

/-! Reclassify CPU slots without replaying the compiled iterator.
The ISA extension loop can read status. Keep its own (smaller) set
of variable fields so that a checked status variant can be reused. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Probe (img : Image) (src : File) where
  blocks : Nat
  trace : Trace (probeMask src) (Feature.data img src) Feature.Final Feature.start blocks

variable {img : Image} {src dt sample : File} {n target : Nat}

theorem Probe.apply (p : Probe img sample) (ok : agrees (probeMask sample) sample dt = true) :
    Feature.Verified img dt p.blocks :=
  Feature.verifiedOfTrace (((Agreement.check ok).features img).assemble p.trace)

namespace Certificate

def original (c : Certificate img src n) : Probe img src := ⟨c.features,c.probe⟩

/-- Pure byte, parser and schedule checks. These do not invoke Reloc.run.
The number of enabled CPUs in the target may differ from the template. -/
def accepts (c : Certificate img src n) (dt : File) (target : Nat) : Bool :=
  agrees (scanMask src) src dt &&
  decide (Geometry.DecodeRoute.offset dt = Geometry.DecodeRoute.offset src) &&
  metadata img dt (schedule img dt c.route.children) target

def reuseWith (c : Certificate img src n) (p : Probe img sample)
    (ok : c.accepts dt target = true) (probe : agrees (probeMask sample) sample dt = true) :
    Reloc.Certificate img dt target := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact c.reconfigure (Agreement.check ok.1.1) ok.1.2 ok.2 (p.apply probe)

def reusable (c : Certificate img src n) (dt : File) (target : Nat) : Bool :=
  c.accepts dt target && agrees (probeMask src) src dt

def reuse (c : Certificate img src n) (ok : c.reusable dt target = true) :
    Reloc.Certificate img dt target :=
  c.reuseWith c.original (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

end Certificate

/-- Locate a CPU by its index among CPU nodes, without counting cpu-map. -/
def cpuNode (dt : File) (index : Nat) : Option Fdt.Node := do
  let tree ← Fdt.parse dt
  (tree.children.filter (·.named "cpu"))[index]?

private def replace (dt : File) (p : Fdt.Field) (n value : Nat) : Option File := do
  guard (p.len == n && p.off + n ≤ dt.size && dt.size ≤ dt.chunks.length * MachCSL.Binary.chunkSize)
  return Edit.write dt p.off n value

/-- Edit only the 32-bit reg cell. The launch check still enforces the
ID range, uniqueness and the presence of the requested boot hart. -/
def withId (dt : File) (index : Nat) (id : BitVec 32) : Option File := do
  let node ← cpuNode dt index
  replace dt (← node.get "reg") 4 id.toNat

/-- The two status strings supported by this counting proof are both
five bytes with their terminator. Other encodings require another path. -/
def withStatus (dt : File) (index : Nat) (enabled : Bool) : Option File := do
  let node ← cpuNode dt index
  replace dt (← node.get "status") 5 (if enabled then 0x6f6b617900 else 0x6661696c00)

def withTimebase (dt : File) (hz : BitVec 32) : Option File := do
  let tree ← Fdt.parse dt
  replace dt (← tree.cpus.get "timebase-frequency") 4 hz.toNat

end M0.Runtime.Reloc.Family
