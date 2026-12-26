import M0.Runtime.Reloc.Certified
import M0.Runtime.Reloc.VirtRoute
import M0.Runtime.Reloc.Processor

/-! Small regressions for the boundary between byte certificates,
relocatable execution and the real machine state. -/

namespace Tests.Reloc
open MachCSL M0 M0.Early M0.Runtime.Reloc

example : Value.sub (.ptr 24) (.ptr 7) = some (.lit 17) := by decide
example : Value.add (.ptr 1) (.ptr 2) = none := by decide
example : Value.band (.ptr 15) (.lit (-8)) = some (.ptr 8) := by decide
-- Eight-byte alignment alone does not justify a stronger mask.
example : Value.band (.ptr 15) (.lit (-16)) = none := by decide

private def cells : Cells := [⟨0,8,.lit 0x1122334455667788⟩,⟨8,8,.ptr 24⟩]
private def changed := Cell.put ⟨3,1,.lit 0xaa⟩ cells

example : peek 3 1 cells = some (.lit 0x55) := by decide
example : peek 3 1 changed = some (.lit 0xaa) := by decide
example : peek 0 8 changed = none := by decide
example : peek 8 8 changed = some (.ptr 24) := by decide
example : peek 8 1 changed = none := by decide

private def plain : Span := ⟨0x80000000,8,fun _ => 0⟩
private def flip (j : Nat) : Span := { plain with bytes := fun k => if k = j then 1 else 0 }

example : Snapshot.same plain (flip 8) = true := by decide
example : Snapshot.same plain (flip 7) = false := by decide
example : Snapshot.same plain {plain with len := 7} = false := by decide
example : Snapshot.same plain {plain with base := plain.base + 1} = false := by decide

example : cpuName ⟨5,[0x3040757063]⟩ 0 5 = true := by decide +kernel
example : cpuName ⟨4,[0x3040757063]⟩ 0 5 = false := by decide +kernel
example : cpuName ⟨7,[0x70616d2d757063]⟩ 0 7 = false := by decide +kernel

example : Child.Kind.delta (.cpu true) = 1 := rfl
example : Child.Kind.delta (.cpu false) = 0 := rfl
example : Child.Kind.delta .topology = 0 := rfl
example (img : Image) (dt : File) :
    Child.check img dt (Child.counting true) ⟨0,0,0,0,0⟩ = false := by kernel_rfl

-- The first linked block saves the caller and reaches slice::split.
-- Removing access to just the last byte of the link slot must stop it.
private def entry := M0.Runtime.Reloc.Args.start ⟨0,[]⟩
private def stackOnly (limit : Nat) : Data :=
  ⟨fun _ => 0,0,fun _ => 0,fun j => j < limit,fun _ _ => none⟩

example : (Cut.advance (stackOnly 0xe10) entry 1).map Cut.pc = some KA.splitNext := by
  kernel_rfl

example : Cut.advance (stackOnly 0xe0f) entry 1 = none := by kernel_rfl

example : (Cut.advance (stackOnly 0xe10) entry 1).bind
    (fun c => lookup 0xe08 8 c.cells) = some (.lit (KA.chosen + 0x3c)) := by kernel_rfl

example : (Cut.advance (stackOnly 0xe10) entry 1).bind
    (fun c => lookup 0xe08 8 c.cells) ≠ some (.lit (KA.chosen + 0x40)) := by decide +kernel

-- SRLIW first truncates to 32 bits and sign extends its 32-bit result.
example : (Regs.init.set 5 (.lit 0xffffffffffffffff)).integer (.srliw 5 24) =
    some (.lit 255) := by decide +kernel
example : (Regs.init.set 5 (.lit 0x80000000)).integer (.srliw 5 0) =
    some (.lit 0xffffffff80000000) := by decide +kernel
example : Regs.init.integer (.srliw 5 24) = none := by decide +kernel

-- The search must leave the saved DTB, first RAM record and count intact.
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x6d10 = false := by kernel_rfl
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x9d1f = false := by kernel_rfl
example (img : Image) (dt : File) : (Discover.data img dt).writable 0x9d20 = true := by kernel_rfl

-- Both searches return None, but at different addresses in the caller.
private def returned (j : Nat) : Cut := Cut.freeze Runtime.Geometry.CollectEnd.pc
  (Reserve.seed Runtime.Geometry.CollectEnd.initial [⟨j,8,.lit 0⟩])
example : Reserve.noInitrd (returned 0x9e08) = true := by kernel_rfl
example : Reserve.noInitrd (returned 0x9de8) = false := by kernel_rfl
example : Reserve.noInitrd (returned 0x9d58) = false := by kernel_rfl
example (xs : Bytes) : Reserve.flag xs &&& 1 = 0 := Reserve.mask xs

-- Only offsets strictly inside the bound of Env.below are non-null.
example : Value.sltu (.lit 0) (.ptr 0) = some (.lit 1) := by decide
example : Value.sltu (.lit 0) (.ptr 0xffffffff) = some (.lit 1) := by decide
example : Value.sltu (.lit 0) (.ptr 0x100000000) = none := by decide
example : Value.sltu (.lit 1) (.ptr 0) = none := by decide
example : Value.sltu (.lit 5) (.lit 4) = some (.lit 0) := by decide

-- The last stack byte before saved s11 is writable. The slot is protected.
example (img : Image) (dt : File) : (Feature.data img dt).writable 0x3ee7 = true := by kernel_rfl
example (img : Image) (dt : File) : (Feature.data img dt).writable 0x3ee8 = false := by kernel_rfl

private def masks (high : PAddr) := Cut.freeze Feature.stop
  ⟨Regs.init.set 2 (.lit KernelInit.frameSP),[⟨0x3cf0,8,.lit KernelInit.Isa.low⟩,⟨0x3cf8,8,.lit high⟩]⟩

example : Feature.Final (masks KernelInit.Isa.high) := by decide +kernel
example : ¬Feature.Final (masks (KernelInit.Isa.high+1)) := by decide +kernel
example : ¬Feature.Final {masks KernelInit.Isa.high with pc := KA.cpus} := by decide +kernel
example : Child.Route.flags ⟨0,[]⟩ = none := by decide +kernel
example : hartCountOK ⟨0,[]⟩ 1 = false := by decide +kernel

end Tests.Reloc
