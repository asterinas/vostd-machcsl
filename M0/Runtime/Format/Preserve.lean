import M0.Runtime.Format.ReadOnly
import M0.Safety.Certified

/-! Carry the ELF data facts to the selected boot hart. The per-CPU
page copies are accounted for by the same allocator footprint that
protects the persisted hardware ID. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Reloc Metadata

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def callWithConstants (img : Image) (ap : Nat) : Prop :=
  ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) ap =
    some (Allocation.invoke,t) ∧ Arguments i.config t ∧ ReadOnly img t.mem

theorem callWithConstants.atCall {ap : Nat} (h : i.callWithConstants img ap) :
    AtCall i.config (i.commonStart img) ap := by
  obtain ⟨t,run,args,_⟩ := h
  exact ⟨t,run,args⟩

theorem certifiedConstants (c : Certificate img dt i.config.harts)
    (h : Geometry.Suitable i.config) (ok : i.tailOK img = true) :
    ∃ ap, i.callWithConstants img ap := by
  have mapped := i.mappedOfSuitable h
  have bridge := i.afterRegionsOfProbe h ok (i.certifiedProbe c h ok mapped).1
  obtain ⟨s,initial⟩ := i.extension h ok mapped c.header c.chosen c.ram c.tables
  obtain ⟨_,_,_,_,pref,pub,cpus,rel⟩ := (Snapshot.splitAt initial.reached).mpr (bridge s initial)
  obtain ⟨_,_,exec,args,xs,mem⟩ := c.route.run (i.plan h) ok mapped pub cpus c.cpus
  obtain ⟨t,real,related⟩ := View.simulation.run rel exec
  refine ⟨_,t,Replay.Program.chain pref real,args.simulate View.simulation related,?_⟩
  exact ReadOnly.simulate (ReadOnly.published (Reserve.top ok) pub xs)
    View.simulation (mem ▸ related.2)

theorem retained {ap : Nat} {t : State} (h : Geometry.Suitable i.config)
    (call : i.callWithConstants img ap)
    (run : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
      (ap + suffixBlocks i.config) = some (KA.fmtWrite,t)) :
    ReadOnly img t.mem := by
  let p := i.plan h
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ p.layout
  obtain ⟨u,exec,args,ro⟩ := call
  obtain ⟨v,first,rel⟩ := R.run start exec
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.capacity)
  have mapped : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h)
  obtain ⟨out,last,_,_,keep⟩ := completeRetaining p (i.linearBound p mapped)
    (space.transport (Allocation.runShape first)) (args.simulate R rel)
  have eq := (Prod.mk.inj (Option.some.inj (run.symm.trans (Replay.Program.chain first last)))).2
  subst t
  intro a n hit
  have safe := ReadOnly.stable hit
  exact keep ((ro.simulate R rel.2) hit) safe.1 safe.2

end M0.Runtime.Input
