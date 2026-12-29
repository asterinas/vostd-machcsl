import M0.Certificates.Family.Transfer
import M0.Certificates.Family.Resources

/-! Reclassify CPU slots without replaying the compiled iterator.
The ISA extension loop can read status. Keep its own (smaller) set
of variable fields so that a checked status variant can be reused. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Probe (img : Image) (src : File) where
  blocks : Nat
  proof : FeatureProof img src blocks

variable {img : Image} {src dt sample : File} {n target : Nat}

theorem Probe.apply (p : Probe img sample) (ok : agrees (probeMask sample) sample dt = true) :
    Feature.Verified img dt p.blocks :=
  p.proof (Agreement.check ok)

namespace Certificate

def original (c : Certificate img src n) : Probe img src := ⟨c.features,c.probe⟩

/-- Pure byte, parser and schedule checks. These do not invoke Reloc.run.
The number of enabled CPUs in the target may differ from the template. -/
def accepts (c : Certificate img src n) (dt : File) (target : Nat) : Bool :=
  agrees (scanMask src) src dt &&
  decide (bankSignature dt = bankSignature src) &&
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

def RegLayout (dt : File) (p : Fdt.Field) : Prop :=
  p.len = 4 ∨ p.len = 8 ∧ Fdt.word dt p.off = 0

instance (dt : File) (p : Fdt.Field) : Decidable (RegLayout dt p) := by
  unfold RegLayout
  infer_instance

theorem RegLayout.size {dt : File} {p : Fdt.Field} (h : RegLayout dt p) :
    (regSlot p).size = 4 := by
  rcases h with w | ⟨w,_⟩ <;> simp [regSlot,w]

theorem RegLayout.read {dt : File} {p : Fdt.Field} {node : Fdt.Node}
    (h : RegLayout dt p) (reg : node.get "reg" = some p) :
    Fdt.regId dt node = some (Fdt.word dt (regSlot p).start) := by
  rcases h with w | ⟨w,high⟩
  · exact Fdt.regId_of_cell (by simp [Fdt.cell,reg,guard,w,regSlot])
  have suffix (n : Nat) : Fdt.be dt p.off (4+n) = Fdt.be dt (p.off+4) n := by
    induction n with
    | zero => exact high
    | succ n ih => rw [Nat.add_succ,Fdt.be,Fdt.be,ih,Nat.add_assoc]
  simpa [Fdt.regId,reg,guard,w,regSlot,Fdt.word] using suffix 4

/-- Replace only the low word of a lossless one- or two-cell hart ID.
An invalid upper word is rejected before the edit. -/
def withId (dt : File) (index : Nat) (id : BitVec 32) : Option File := do
  let node ← cpuNode dt index
  let field ← node.get "reg"
  guard (RegLayout dt field)
  guard ((regSlot field).start + 4 ≤ dt.size ∧ dt.size ≤ dt.chunks.length * MachCSL.Binary.chunkSize)
  return Edit.write dt (regSlot field).start 4 id.toNat

/-- Equal-width payloads can be changed in place. "no" is simply a
two-byte mismatch for the ELF's "ok" test. It is not a claim about a
standard DTB encoding of a disabled hart. -/
inductive StatusWidth where
  | usual
  | short

abbrev StatusWidth.size : StatusWidth → Nat
  | .usual => 5
  | .short => 3

abbrev StatusWidth.value (enabled : Bool) : StatusWidth → Nat
  | .usual => if enabled then 0x6f6b617900 else 0x6661696c00
  | .short => if enabled then 0x6f6b00 else 0x6e6f00

def StatusWidth.ofLength : Nat → Option StatusWidth
  | 5 => some .usual
  | 3 => some .short
  | _ => none

def withStatus (dt : File) (index : Nat) (enabled : Bool) : Option File := do
  let node ← cpuNode dt index
  let field ← node.get "status"
  let width ← StatusWidth.ofLength field.len
  replace dt field width.size (width.value enabled)

def withTimebase (dt : File) (hz : BitVec 32) : Option File := do
  let tree ← Fdt.parse dt
  replace dt (← tree.cpus.get "timebase-frequency") 4 hz.toNat

end M0.Runtime.Reloc.Family
