import M0.Certificates.Checks.NameBytes
import M0.Certificates.Generation.Observation

/-! Infer a portable byte observation for each positive ASCII byte read
from a node name or the strings block. Keep actual compared keys and
wide loads available as exact observations. A proposal can always miss. -/
namespace M0.Runtime.Reloc.Pattern.NameBytes
open MachCSL M0.Early Family

/-- The RAM search asks for these property names. Retain exact reads
for any root or memory property with a length that may reach memcmp. -/
def compared (dt : File) : List Hole := Id.run do
  let some t := Fdt.parse dt | return []
  let widths := ["reg","#size-cells","#address-cells"].map String.utf8ByteSize
  return (t.root.props ++ t.memory.props).filterMap fun (key,field) =>
    if widths.contains key.length then
      some ⟨Fdt.word dt 12 + Fdt.word dt (field.off-4),key.length⟩
    else none

private def project (p : Params) (first len : Nat) (pinned : List Hole) (strings : Bool)
    (a : Arg) (x : Value) : Arg := Id.run do
  let .lit v := x | return Arg.const x
  if let some arg := Observation.descriptor p a v then return arg
  let .ptr w := a | return Arg.const x
  if 0 < v.toNat ∧ v.toNat < 128 then
    if w.axis == .body && first ≤ w.low.toNat && w.low.toNat < first+len then
      return .lit ⟨.unitByte (2*w.low.toNat),1⟩
    if strings && w.axis == .names &&
        pinned.all (fun q => decide (q.outside (w.eval p).toNat 1)) then
      return .lit ⟨.unitByte (2*w.low.toNat+1),1⟩
  return Arg.const x

def collect [Stack.Window] (d : Data) (p : Params) (write : Nat → Bool) (seed : ISA.Snapshot)
    (budget : Nat) (stop : Nat → PAddr → Bool)
    (node : Option (Nat × Nat) := none) (pinned : List Hole := []) :
    Except String (Nat × List (List Probe) × ISA.Snapshot) :=
  let (off,len) := node.getD (0,0)
  let run (f : Arg → Value → Arg) := Observation.collect d p write seed budget stop f
  match run (project p (off+4) len pinned true) with
  | .ok x => .ok x
  -- A comparison may depend on an exact byte value. Retry with only
  -- the short unit-address range before falling back to ordinary cuts.
  | .error _ => run (project p (off+8) (if node.isSome then 3 else 0) [] false)

end M0.Runtime.Reloc.Pattern.NameBytes
