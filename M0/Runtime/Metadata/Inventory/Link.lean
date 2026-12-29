import M0.Runtime.Metadata.Inventory.Proof

/-! Link the first scan result to the complete allocator inventory.
The address-level characterization hides the concrete subdivision
into low/high and left/right pieces from subsequent proofs. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early M0.Mapped Allocation Borrow
open Iris Iris.BI Iris.ProofMode
open Scan (Model model)

variable {s t u : State} {b : BootConfig} {c : Pools.Cursors} {r : FreeRAM} {a : PAddr}

theorem ready (scan : Scan.Post (model b c) u s) (source : Mark.Source b s)
    (fresh : Slot.Fresh b s.mem) : Ready b c s :=
  ⟨scan.inputs,scan.outcome,source,fresh⟩

def Used (m : Model) (a : PAddr) : Prop :=
  ((m.used .low).contains a ∨ (m.used .high).contains a) ∧
    ¬(m.d.base ≤ a ∧ a < m.d.stop)

theorem Post.used (post : Post b c s t) (frame : Slot.Frame b a)
    (hit : Used (model b c) a) : Fill.Owned b t.mem a := by
  obtain ⟨i,mem,inside⟩ := ((model b c).coverage a).mpr hit
  exact post.occupied i mem a inside frame

theorem Post.unused (post : Post b c s t) (frame : Slot.Frame b a)
    (miss : ¬Used (model b c) a) : Slot.Cell b t.mem a :=
  post.cell a frame fun i mem hit => miss (((model b c).coverage a).mp ⟨i,mem,hit⟩)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (h : Ready b c s) :
    (contract (GF := GF) cpu b c s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,execution,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Metadata.Inventory
