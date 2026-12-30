import M0.Certificates.Checks.NameBytes
import M0.Certificates.Checks.LookupShape.Proof
import M0.Certificates.Checks.Search
import M0.Certificates.Checks.Discovery

/-! Terminal states use the ordinary RAM and CPU contracts. A lower
bound on the unused suffix is only a proposal for the symbolic extent. -/
namespace M0.Runtime.Reloc.Pattern.LookupShape
open MachCSL M0.Early Family Allocation.Processors

/-- Name offsets and structure lengths differ by the shift of the
structure block. Both shifts are multiples of the machine word size. -/
def inputs (dt : File) (stop : Nat) : Option Params := do
  let room := Fdt.word dt 36 - stop
  let shift := (Fdt.word dt 8 - 56)/8*8
  let p ← parameters dt 0 (shift+room/8*8) 0 0 0 0 0 0
  return p.withBytes dt .structOffset

def cpuParams (dt : File) (pos : Nat) := inputs dt (pos+4)
def ramParams (dt : File) := inputs dt ((bank dt).start - Fdt.word dt 8 + 32)

def cpuCode (x : LookupShape) := x.checked Search.room
def ramCode (x : LookupShape) := @checked Stack.Window.deep x Discovery.room

def cpus (x : LookupShape) (img : Image) (dt : File) (parent pos n : Nat) :=
  n == x.blocks && x.fits (cpuParams dt pos) (scanMask dt) (Enter.data dt (roBytes img))
    (Cut.freeze KA.cpus Enter.initial)
    (fun t => t.pc = Buffer.startPC ∧ Enter.Answer dt parent pos t.model)

def ram (x : LookupShape) (img : Image) (dt : File) :=
  @fits Stack.Window.deep x (ramParams dt) (scanMask dt) (Discover.data img dt)
    (Cut.freeze KA.fdtMemory Discover.start)
    (fun t => t.pc = Geometry.DecodeStart.pc ∧ Discover.Answer dt t.model) (by infer_instance)

variable {x : LookupShape} {img : Image} {dt : File}

theorem enter {r : Child.Route} (code : x.cpuCode = true)
    (ok : x.cpus img dt r.children.parent r.children.start r.lookupBlocks = true) :
    Family.enter img dt r = true := by
  obtain ⟨n,ok⟩ := Bool.and_eq_true_iff.mp ok
  apply enterTrace.checked
  unfold enterTrace
  rw [beq_iff_eq.mp n]
  exact trace code ok

theorem discover (code : x.ramCode = true) (ok : x.ram img dt = true) :
    Family.discover img dt x.blocks = true := by
  apply memoryTrace.checked
  exact @trace Stack.Window.deep x _ _ _ _ _ _ code ok

end M0.Runtime.Reloc.Pattern.LookupShape
