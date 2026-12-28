import M0.Runtime.Processors.MapFile

/-! Skip a child called cpu-map at any position in the device tree.
The loop issues another iterator call without changing the 64-bit
counter, the iterator, or any other byte of machine memory. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Allocation.Processors.CpuMap
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report
open M0.Runtime.Node.Cpus

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

variable {b : BootConfig} {r : RegMap} {m : Memory} {i : Nat}
  {st : Bytes} {pa : PAddr} {dt : File} {pos left j : Nat} {name : Fdt.Name}

/-- The start address and bound are file-relative. The string bytes
may be at any position, including an unaligned one. -/
theorem fromName (p : Plan b allowHigh) (h : Live r i) (reader : Node.Property.Reader b.ram m pa dt)
    (parsed : Fdt.cstr dt pos left = some name) (short : Skippable name)
    (ret : Returned st (Node.Name.location pa pos) name.length) :
    ∃ q, program.run b.ram backPC (Node.frame r st m) (2*name.length+9) =
      some (KA.fdtChild,Node.frame q st m) ∧ Skipped r q i := by
  have tag := returnedTag reader parsed short ret
  change ∃ q, program.run b.ram backPC ⟨r,memory st m⟩ (2*name.length+9) =
    some (KA.fdtChild,⟨q,memory st m⟩) ∧ Skipped r q i
  exact skip p h (ret.node m) (tag.plain.nonzero tag.lo) tag

theorem more (p : Plan b allowHigh) (h : Live r i) (reader : Node.Property.Reader b.ram m pa dt)
    (name : Fdt.cstr dt pos left = some (Fdt.ascii "cpu-map"))
    (ptr : read st 0x3e00 8 = Node.Name.location pa pos) (len : read st 0x3e08 8 = 7) :
    ∃ q, program.run b.ram backPC (Node.frame r st m) 23 =
      some (KA.fdtChild,Node.frame q st m) ∧ Skipped r q i := by
  have ret : Returned st (Node.Name.location pa pos) (Fdt.ascii "cpu-map").length := ⟨ptr,len⟩
  have found := fromName p h reader name topology ret
  rw [show 2*(Fdt.ascii "cpu-map").length+9 = 23 by decide +kernel] at found
  exact found

/-- This variant takes the offset of the FDT_BEGIN_NODE token relative
to the start of the structure block. -/
theorem child (p : Plan b allowHigh) (h : Live r i) (reader : Node.Property.Reader b.ram m pa dt)
    (name : Node.Descendant.childName dt j = some (Fdt.ascii "cpu-map"))
    (ptr : read st 0x3e00 8 = Node.Property.address pa dt (j+4)) (len : read st 0x3e08 8 = 7) :
    ∃ q, program.run b.ram backPC (Node.frame r st m) 23 =
      some (KA.fdtChild,Node.frame q st m) ∧ Skipped r q i :=
  more (pos := Fdt.word dt 8 + (j+4)) (left := Fdt.word dt 36 - (j+4)) p h reader name ptr len

/-- The machine branch and the logical filter agree even when the
properties of the topology node have not yet been inspected. -/
theorem agrees (p : Plan b allowHigh) (h : Live r i) (reader : Node.Property.Reader b.ram m pa dt)
    (node : Fdt.Node) (parsed : Fdt.cstr dt pos left = some node.name)
    (short : Skippable node.name) (ret : Returned st (Node.Name.location pa pos) node.name.length) :
    Fdt.hartId dt node = none ∧
    ∃ q, program.run b.ram backPC (Node.frame r st m) (2*node.name.length+9) =
      some (KA.fdtChild,Node.frame q st m) ∧ Skipped r q i :=
  ⟨short.hartId dt,fromName p h reader parsed short ret⟩

end M0.Runtime.Allocation.Processors.CpuMap
