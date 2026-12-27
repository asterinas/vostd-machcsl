import M0.Runtime.Reloc.Boot
import M0.Runtime.Reloc.Pattern
import M0.Runtime.Reloc.Pattern.Search

/-! Propose a CPU schedule from the verified iterator pattern or by
following the linked iterator. Return PCs, cursor offsets, name lengths
and step counts are checked again by Route.valid. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child.Route

open Allocation Allocation.Processors Node.Cpus

/-- This bounded search is only used to propose witnesses. The proof
checks the exact run without assuming that this search succeeds. -/
private def untilReturn (d : Data) (entry stop : PAddr) (initial : Model)
    (budget : Nat) : Option (Nat × Model) := do
  let mut pc := entry
  let mut s := initial
  for j in [:budget] do
    let (nextPC,t) ← Reloc.step program d pc s
    if nextPC == stop then return (j+1,t)
    pc := nextPC
    s := t
  none

private def cursor (dt : File) (t : Model) (slot : Nat) : Option Nat := do
  let some (.ptr k) := Reloc.lookup slot 8 t.cells | none
  guard (Fdt.word dt 8 ≤ k.toNat)
  return k.toNat - Fdt.word dt 8

def propose (img : Image) (dt : File) (budget := 200000) : Option Route := do
  let tree ← Fdt.parse dt
  let ro := roBytes img
  let (blocks,parent,start) ←
    if Pattern.Search.count ≤ budget && Pattern.Search.fits img dt 520 568 Pattern.Search.count then
      some (Pattern.Search.count,520,568)
    else do
      let (n,t) ← untilReturn (Enter.data dt ro) KA.cpus Buffer.startPC Enter.initial budget
      pure (n,← cursor dt t 0x3d88,← cursor dt t 0x3d60)
  let mut pos := start
  let mut children := #[]
  for node in tree.children do
    let kind ← if node.named "cpu" then some (Kind.cpu (Fdt.hartId dt node).isSome)
      else if node.name == Fdt.ascii "cpu-map" then some Kind.topology else none
    let f := counting children.isEmpty
    let step : Step := ⟨parent,pos,0,node.name.length,0⟩
    let candidate := match kind with
      | .topology => Pattern.Topology.candidate dt step
      | .cpu _ =>
        let n := ((Pattern.Form.ofLength step.length).map Pattern.Form.blocks).getD 0
        {step with stop := pos+400, blocks := n}
    let (n,stop) ← if candidate.blocks ≤ budget && Pattern.shared img dt children.isEmpty candidate then
        some (candidate.blocks,candidate.stop)
      else do
        let (n,u) ← untilReturn (raw dt ro (writable f)) KA.fdtChild f.ret
          (Child.start f step dt) budget
        pure (n,← cursor dt u f.cursor)
    guard (pos < stop)
    children := children.push (Item.mk {step with stop,blocks := n} kind)
    pos := stop
  return ⟨blocks,⟨parent,start,children.toList⟩⟩

def flags (dt : File) : Option (List Bool) := do
  let t ← Fdt.parse dt
  let nodes := t.children.filter (·.named "cpu")
  return nodes.map fun x => (Fdt.hartId dt x).isSome

end Child.Route

/-- Check the CPU count against the resource parser independently of
RAM size, physical placement and the firmware stub. -/
def hartCountOK (dt : File) (harts : Nat) : Bool :=
  match discover dt with
  | some r => r.ids.length == harts
  | none => false

theorem hartCount_eq {dt : File} {pa : PAddr} {fw harts : Nat} {m : MachineConfig}
    (i : Input m dt pa fw) (h : hartCountOK dt harts = true) :
    i.config.harts = harts := by
  simp only [hartCountOK,i.decoded,beq_iff_eq] at h
  exact h

end M0.Runtime.Reloc
