import M0.Certificates.Checks.ISA.TailFrames

/-! From the last status to the ISA return. The map occupies the next
subtree. Each additional core uses the same transition as the first
complete iteration, with one of three suffix lengths. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Tail

def arrival : Topology.Slice :=
  ⟨⟨.body,400⟩,⟨.remaining,followingRoom⟩,⟨.body,460⟩,⟨.remaining,followingRoom - 60⟩⟩

private def descendReads (off : Bool) (form : Form) : Footprint :=
  let t := (Topology.reads true form).buckets.map fun b =>
    b.map fun x => {x with addr := shiftArg x.addr}
  let status := if off then ((iteratorReads true .one).buckets.headD []).take 8 else []
  ⟨(iteratorReads off .one).index,(status ++ t.headD []) :: t.tail⟩

def descend (off : Bool) (form : Form) : Segment :=
  ⟨previous 0 (if off then entry else resume), headSnap off arrival, descendReads off form,
   (if off then 208 else 172) + Topology.blocks form,.plain⟩

def core (off : Bool) (form : Form) : Segment :=
  ⟨headSnap off Topology.before, headSnap off (Topology.after false),
   Topology.reads false form, Topology.blocks form,.plain⟩

private def mapName (i v : PAddr) : Probe := ⟨.ptr ⟨.origin,i⟩,.lbu,.literal v⟩

private def finishReads : Footprint :=
  let t := Topology.closeReads.buckets
  let name := [mapName 4 99,mapName 5 112,mapName 6 117,mapName 7 45,
     mapName 8 109,mapName 9 97,mapName 10 112]
  let token := [body 20 .lbu 0,body 21 .lbu 0,body 22 .lbu 0,body 23 .lb 2]
  ⟨Probe.index,[[],name ++ t[1]?.getD [],token ++ t[2]?.getD []]⟩

def finish (off : Bool) : Segment :=
  ⟨headSnap off Topology.before,endSnap off Topology.before,finishReads,47,.plain⟩

theorem descend_ok (off : Bool) (form : Form) : (descend off form).checked = true := by
  cases off <;> cases form <;> kernel_rfl

theorem core_ok (off : Bool) (form : Form) : (core off form).checked = true := by
  cases off <;> cases form <;> kernel_rfl

theorem finish_ok (off : Bool) : (finish off).checked = true := by
  cases off <;> kernel_rfl

end Tail
end M0.Runtime.Reloc.Pattern.ISA
