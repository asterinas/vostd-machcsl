import M0.Runtime.Format.ReadOnly
import M0.Runtime.Kspace.Cache.Seed

/-! The formatter constants and the borrower's mutable cells
are recovered from one CPU enumeration. The same simulation and
allocator frame carry these words to the formatting call. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Reloc Metadata Metadata.Borrow

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def callWithConstants (img : Image) (ap : Nat) : Prop :=
  ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) ap =
    some (Allocation.invoke,t) ∧ Arguments i.config t ∧ ReadOnly img t.mem ∧ FirstCells t.mem ∧ Kspace.Cache.Seed img t.mem

theorem callWithConstants.atCall {ap : Nat} (h : i.callWithConstants img ap) :
    AtCall i.config (i.commonStart img) ap := by
  obtain ⟨t,run,args,_⟩ := h
  exact ⟨t,run,args⟩

theorem certifiedConstants (c : Certificate img dt i.config.harts)
    (h : Geometry.Suitable i.config) (ok : i.tailOK img = true) :
    ∃ ap, i.callWithConstants img ap := by
  have mapped := i.mappedOfSuitable h
  obtain ⟨s,_,_,old,pub,init,run,beginning,loop,src⟩ := Feature.ready i c h ok mapped
  obtain ⟨v,last,done⟩ := IsaExit.run (i.plan h) src
  have path := Replay.Program.chain run last
  have keep : Feature.Preserved s.mem v.mem := Feature.preserved beginning loop done
  have cache := (Kspace.Cache.Seed.atExtension i c h ok old).probe keep
  have cells := (i.firstAtExtension c h ok old).probe keep
  obtain ⟨v',r,st,rest,run',ready,rel⟩ :=
    Feature.reached old init pub (Reserve.top ok) path keep done
  have eq : v' = v := (Prod.mk.inj (Option.some.inj (run'.symm.trans path))).2
  subst v'
  have before := cells.project ready.source.space rel.2
  obtain ⟨u,head,live,kept⟩ := Allocation.Processors.fromSelectionKeep (i.plan h) h.prefer ready
  obtain ⟨xs,tail,entry,view⟩ := Select.rebuild live kept ready.source.space.sep (Reserve.top ok)
  have template := ((cache.project ready.source.space rel.2).selection kept).project entry.data.space view
  have atCpus := (before.selection kept).project entry.data.space view
  have published : Node.PublishedFrom pa dt (Snapshot.data pa dt img tail) img := ⟨tail,rfl⟩
  obtain ⟨_,t,exec,args,ys,mem⟩ := c.route.run (i.plan h) ok mapped published entry c.cpus
  have data : ReadOnly img t.mem ∧ FirstCells t.mem ∧ Kspace.Cache.Seed img t.mem := by
    rw [mem]
    exact ⟨ReadOnly.published (Reserve.top ok) published ys,atCpus.newStack ys,template.newStack ys⟩
  have localView : View.simulation.holds
      ⟨u.regs,Select.mem xs pa dt img tail⟩ u := ⟨rfl,view⟩
  obtain ⟨_,body,rel₁⟩ := View.simulation.run localView exec
  obtain ⟨_,suffix,rel₂⟩ := View.simulation.run rel (Replay.Program.chain head body)
  exact ⟨_,_,Replay.Program.chain old.reached (Replay.Program.chain path suffix),
    (args.simulate View.simulation rel₁).simulate View.simulation rel₂,
    ReadOnly.simulate (ReadOnly.simulate data.1 View.simulation rel₁.2) View.simulation rel₂.2,
    (data.2.1.simulate View.simulation rel₁.2).simulate View.simulation rel₂.2,
    (data.2.2.simulate View.simulation rel₁.2).simulate View.simulation rel₂.2⟩

theorem retained {ap : Nat} {t : State} (h : Geometry.Suitable i.config)
    (call : i.callWithConstants img ap)
    (run : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
      (ap + suffixBlocks i.config) = some (KA.fmtWrite,t)) :
    ReadOnly img t.mem ∧ FirstCells t.mem ∧ Kspace.Cache.Seed img t.mem := by
  let p := i.plan h
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ p.layout
  obtain ⟨u,exec,args,ro,cells,cache⟩ := call
  obtain ⟨v,first,rel⟩ := R.run start exec
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.end_le)
  have mapped : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h)
  obtain ⟨out,last,_,_,keep⟩ := completeRetaining p (i.linearBound p mapped)
    (space.transport (Allocation.runShape first)) (args.simulate R rel)
  have eq := (Prod.mk.inj (Option.some.inj (run.symm.trans (Replay.Program.chain first last)))).2
  subst t
  constructor
  · intro a n hit
    have safe := ReadOnly.stable hit
    exact keep ((ro.simulate R rel.2) hit) safe.1 safe.2
  constructor
  · apply (cells.simulate R rel.2).move
    intro a j value cell word
    apply keep word
    all_goals cases cell <;> decide +kernel
  intro cell
  exact keep ((cache.simulate R rel.2) cell) (by cases cell <;> decide +kernel +revert)
    (by cases cell <;> decide +kernel +revert)

end M0.Runtime.Input
