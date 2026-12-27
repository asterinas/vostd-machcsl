import M0.Runtime.Reloc.Pattern.ISA.LeadReads
import M0.Runtime.Reloc.Pattern.Sound

/-! Find the first memory tuple in the deep stack window. The boot CPU
count changes the header and string offsets. The tuple itself stays
unread until the big-endian decoder takes over. -/
namespace M0.Runtime.Reloc.Pattern.Discovery
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open Geometry

local instance : Stack.Window := Stack.Window.deep

/-- The root search stops at the reg property before reaching /cpus.
Use the corresponding subset of the root and string observations. -/
private def common (q : Probe) : Bool :=
  match q.addr with
  | .ptr w =>
    if w.axis = .fixed then w.low.toNat < 544
    else if w.axis = .names then
      let i := w.low.toNat - 1536
      decide (i ≤ 54 ∨ 64 ≤ i ∧ i ≤ 67 ∨ 209 ≤ i ∧ i ≤ 220 ∨
        302 ≤ i ∧ i ≤ 318 ∨ 390 ≤ i ∧ i ≤ 409)
    else false
  | .lit _ => match q.op with | .lbu => false | _ => true
  | .reg _ => false

private def key (base : PAddr) (s : String) : List Probe :=
  s.toList.mapIdx fun i c => ISA.ro (base + Ascii.idx i) .lbu (Ascii.idx c.toNat)

private def two (i : PAddr) : List Probe :=
  [ISA.Lead.fixed i .lbu 0, ISA.Lead.fixed (i+1) .lbu 0,
   ISA.Lead.fixed (i+2) .lbu 0, ISA.Lead.fixed (i+3) .lb 2]

def reads : Footprint :=
  let extra := key 0xffffffff80281dc8 "/memory" ++ key 0xffffffff80281e70 "#address-cells#size-cells" ++
    key 0xffffffff80281f1a "reg" ++ two 76 ++ two 92
  ⟨ISA.index,ISA.Lead.reads.buckets.mapIdx fun i xs =>
    xs.filter common ++ extra.filter fun q => ISA.index q.addr == i⟩

def start : State :=
  ⟨ParseMemory.final.foldl (fun (r : Bank) p => r.set p.1 (.literal p.2)) Arg.reg,
    [⟨0x6c48,8,.reg 1⟩]⟩

def room (j : Nat) := decide (j < 0x6d10) || (decide (0x9d20 ≤ j) && decide (j < 0x9e40))
def count := 2549

def Final (t : State) : Prop :=
  (DecodeStart.initial.all fun (j,v) => j != 0 && decide (t.regs.get j = .literal v)) = true ∧
  t.regs.get 3 = .reg 3 ∧
  lookup 0x9d20 8 t.cells = some (.ptr (Word.val 544)) ∧
  lookup 0x9d28 8 t.cells = some (.literal 16) ∧
  lookup 0x9d30 8 t.cells = some (.literal 2) ∧
  lookup 0x9d38 8 t.cells = some (.literal 2)

instance (t : State) : Decidable (Final t) := by unfold Final; infer_instance

def checked : Bool :=
  match run reads room KA.fdtMemory start count with
  | none => false
  | some (pc,t) => pc == DecodeStart.pc && decide (Final t)

set_option maxHeartbeats 48000000 in
theorem code : checked = true := by kernel_rfl

end M0.Runtime.Reloc.Pattern.Discovery
