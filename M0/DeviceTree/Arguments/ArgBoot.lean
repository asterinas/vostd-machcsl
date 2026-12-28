import M0.DeviceTree.Arguments.ArgPath

/-! The symbolic chosen-node certificate reaches the first memory
iterator from reset. The same certificate works with direct supervisor
entry and with every boot hart and physical placement satisfying the
board and image contracts. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Runtime.Geometry Iris

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image} {n : Nat}

theorem memoryIterator (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) :
    ∃ s t, program.run i.config.ram KA.nodeFind (i.commonStart img) n =
        some (M0.Args.returnPC,s) ∧ Parser.Start i.config s ∧ s.regs.get 20 = 0 ∧
      s.regs.get 21 = 1 ∧ program.run i.config.ram M0.Args.returnPC s 2063 =
        some (KA.fdtMemory,t) ∧ Parser.Ready i.config s.mem t ∧ Parser.Context i.config t.mem ∧
      ∃ st, s.mem = Reloc.Args.memory i img st := by
  obtain ⟨s,first,src,len,ptr,header,offset,layout⟩ := Reloc.Args.execute i h ok mapped hn trace
  obtain ⟨t,last,ready,ctx⟩ := Parser.start i h src header offset
  exact ⟨s,t,first,src,len,ptr,last,ready,ctx,layout⟩

theorem commonSegment (h : Suitable i.config allowHigh) {pc : PAddr} {t : State}
    (run : program.run i.config.ram KA.nodeFind (i.commonStart img) n = some (pc,t)) :
    ∃ u, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (pc,u) := by
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ (i.plan h).layout
  obtain ⟨u,exec,_⟩ := R.run start run
  exact ⟨u,exec⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootMemoryIterator (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.fdtMemory (n+2063)) := by
  obtain ⟨_,_,left,_,_,_,right,_⟩ := i.memoryIterator h (i.geometryFits h linked.tailLayout fits)
    args.mapped hn trace
  obtain ⟨_,actual⟩ := i.commonSegment k h (Replay.Program.chain left right)
  exact i.bootSegment k a args linked fits (i.plan h).capacity actual

theorem supervisorMemoryIterator (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + dt.size ≤ 2^39) (h : Suitable i.config) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) :
    i.supervisorTo k img (i.segmentPoint (GF := GF) k img KA.fdtMemory (n+2063)) := by
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  obtain ⟨_,_,left,_,_,_,right,_⟩ := i.memoryIterator h (i.geometryFits h linked.tailLayout fits)
    mapped hn trace
  obtain ⟨_,actual⟩ := i.commonSegment k h (Replay.Program.chain left right)
  exact i.supervisorSegment k linked fits reserved bound (i.plan h).capacity actual

end M0.Runtime.Input
