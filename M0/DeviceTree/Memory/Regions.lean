import M0.DeviceTree.Reservations.PublishRun

/-! The published boot-information table is obtained from the actual
ELF execution. No region layout, AP allocation, or processor count is
assumed at the extension-initialization boundary. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def regionBlocks (n search x y : Nat) := reservationPoint n search + Reserve.blocks x y

structure PublishedRegions (b : BootConfig) (s : State) : Prop where
  stack : s.regs.get 2 = KernelInit.linked.second
  link : s.regs.get 1 = KA.ostdInit + 0x12
  gp : bootGP s.regs
  info : s.regs.get 10 = Copy.infoDst
  caller : Report.Word s.mem (Extension.low+24) 8 (KA.startKernel+0xc)
  outer : Report.Word s.mem (Publish.outerPA+8) 8 (KA.riscv_boot+0x18a)
  status : Report.Word s.mem earlyPA 4 2
  regions : Report.Regions b s.mem

theorem PublishedRegions.lift {s t : State} {b : BootConfig} {R : Simulation}
    (h : PublishedRegions b s) (r : R.holds s t) : PublishedRegions b t :=
  ⟨by rw [← r.1]; exact h.stack,by rw [← r.1]; exact h.link,by rw [← r.1]; exact h.gp,
    by rw [← r.1]; exact h.info,R.word r.2 h.caller,R.word r.2 h.outer,
    R.word r.2 h.status,R.regions r.2 h.regions⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {n x y m budget search : Nat}

structure AtExtension (img : Image) (prefixBlocks : Nat) (s : State) : Prop where
  reached : program.run i.config.ram KA.nodeFind (i.commonStart img) prefixBlocks =
    some (KA.extensionInit,s)
  space : Allocation.Space i.config s.mem
  report : PublishedRegions i.config s

theorem extension (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) :
    ∃ t, i.AtExtension img (regionBlocks n search x y) t := by
  obtain ⟨s,r⟩ := i.atReservations h ok mapped hn trace cert
  obtain ⟨t,run,_,d⟩ := Reserve.execute i h ok mapped hn r tables
  exact ⟨t,Replay.Program.chain r.reached run,r.space.transport (Allocation.runShape run),
    d.stack,d.link,d.gp,d.info,d.caller,d.outer,d.status,d.regions⟩

/-- Recover the same six entries on the actual boot hart, retaining the
register and memory state that defines the MachCSL segment checkpoint. -/
def RegionResult (img : Image) (n : Nat) : Prop :=
  ∃ t, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
    some (KA.extensionInit,t) ∧ PublishedRegions i.config t

theorem regionResult (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) :
    i.RegionResult k img (regionBlocks n search x y) := by
  obtain ⟨_,post⟩ := i.extension h ok mapped hn trace cert tables
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ (i.plan h).layout
  obtain ⟨t,run,rel⟩ := R.run start post.reached
  exact ⟨t,run,post.report.lift rel⟩

def AfterRegions (img : Image) (n m : Nat) : Prop :=
  ∀ t, i.AtExtension img n t → Snapshot.ReachedFrom KA.extensionInit pa dt img i.config t m

theorem afterRegionsOfSearch
    (found : ∀ t, i.AtExtension img n t →
      Snapshot.searchFrom KA.extensionInit pa dt img i.config t budget = some m) :
    i.AfterRegions img n m := fun t initial => Snapshot.fromSearch initial.space (found t initial)

theorem afterRegionsOfPrefix (h : Suitable i.config allowHigh)
    (found : i.untilCpus img budget = some (n+m)) : i.AfterRegions img n m := by
  intro t initial
  exact (Snapshot.splitAt initial.reached).mp
    (Snapshot.search_sound (i.spaceCommon img (i.plan h).end_le) found)

theorem callFromRegions {route : Child.Route} (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (trace : Reloc.Args.Verified img dt n)
    (cert : Discover.check img dt search = true) (tables : Reserve.Verified img dt x y)
    (bridge : i.AfterRegions img (regionBlocks n search x y) m)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ steps, Metadata.AtCall i.config (i.commonStart img) (regionBlocks n search x y+m+steps) := by
  have hn : Fdt.word dt (Fdt.word dt 8) ≠ 4 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2).1
  obtain ⟨t,initial⟩ := i.extension h ok mapped hn trace cert tables
  exact i.callFromCpus h ok mapped ((Snapshot.splitAt initial.reached).mpr (bridge t initial)) valid

end M0.Runtime.Input
