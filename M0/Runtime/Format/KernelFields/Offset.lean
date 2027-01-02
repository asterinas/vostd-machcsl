import M0.Runtime.Format.Boot
import M0.Runtime.Format.KernelFields.Static

/-! Recover the offset and the BSS words of the page table and RCU monitor. The
selection frame is restored with exactly the same span layout so the
offset remains visible even though it is not part of the CPU query. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Mapped Reloc Geometry Allocation Metadata
open M0.Rust.PostFdt Report
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

private theorem wordAtExtension {allowHigh : Bool} (c : Certificate img dt i.config.harts)
    (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s)
    {a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (source : ∀ st, Word (Args.memory i img st) a n v) (safe : Globals.Safe a n) :
    Word s.mem a n v := by
  obtain ⟨t,st,d,_,keep⟩ := i.extensionFrame h ok (i.mappedOfSuitable h) c.chosen c.ram c.tables
  have eq : s = t := (Prod.mk.inj (Option.some.inj (old.reached.symm.trans d.reached))).2
  subst s
  exact keep (source st) safe

theorem zeroAtExtension {allowHigh : Bool} (c : Certificate img dt i.config.harts)
    (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s) {a : PAddr} {n : Nat}
    (gap : Allocation.inGap ⟨a.toNat,n⟩) (safe : Globals.Safe a n) :
    Word s.mem a n 0 :=
  i.wordAtExtension c h ok old
    (fun st => Args.zeroField (Args.sep i img h st) (Args.gapSpan i img) gap) safe

theorem fieldsAtExtension {allowHigh : Bool} (c : Certificate img dt i.config.harts)
    (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s) :
    KernelFields.Initial s.mem := by
  intro a n v field
  cases field with
  | loaded =>
    exact i.wordAtExtension c h ok old (fun st => (Args.source i img h st).loaded)
      (by decide +kernel)
  | tableEmpty | tableFlag | rcu =>
    exact i.zeroAtExtension c h ok old (by decide +kernel) (by decide +kernel)

private theorem cpuView {s t : State}
    (old : View.separated s.mem) (pub : Discover.Published img pa dt s.mem)
    (layout : s.mem.map View.area = (i.commonStart img).mem.map View.area)
    (live : Processors.AtCpus i.config t) (kept : Processors.Preserved s.mem t.mem)
    (hi : Tail.apPA.toNat ≤ pa.toNat) :
    ∃ xs tail, let m := Select.mem xs pa dt img tail
      Processors.AtCpus i.config ⟨t.regs,m⟩ ∧ View.simulation.rel m t.mem ∧
      View.simulation.rel t.mem m := by
  have blob := Discover.asSpan (s := Node.blob pa dt) (kept.high (Discover.asWord old pub.file) hi)
  have ro := Discover.asSpan (s := ⟨initRoPA,initRoSize,roBytes img⟩)
    (kept.keep (Discover.asWord old pub.ro)
      (show Selection.Stable initRoPA initRoSize by decide +kernel)
      (show Log.Away initRoPA initRoSize by decide +kernel)
      (show Processors.base.toNat+104 ≤ initRoPA.toNat by decide +kernel))
  have desc := Discover.asSpan (s := ⟨globalPA,56,Find.raw pa dt⟩)
    (kept.keep (Discover.asWord old pub.desc)
      (show Selection.Stable globalPA 56 by decide +kernel)
      (show Log.Away globalPA 56 by decide +kernel)
      (show Processors.base.toNat+104 ≤ globalPA.toNat by decide +kernel))
  obtain ⟨xs,tail,shape,rel⟩ := Select.canonical live.data.space.sep
    (Feature.layout (kept.shape.trans layout)) blob ro desc
  have rev := Select.reverse rel shape
  have held := live.data.keep shape (fun word _ => View.simulation.word rev word)
  exact ⟨xs,tail,⟨live.stack,live.gp,live.link,live.src,live.out,live.tree,held⟩,rel,rev⟩

/-- The prefix supplies the live static data at AP allocation. Later
consumers use these facts without reopening the parser certificate. -/
def apFields (img : Image) : Prop :=
  ∃ ap t, program.run i.config.ram KA.nodeFind (i.commonStart img) ap =
    some (Allocation.invoke,t) ∧ Arguments i.config t ∧ KernelFields.Initial t.mem

theorem fieldsAtAP (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true) : i.apFields img := by
  have mapped := i.mappedOfSuitable h
  obtain ⟨s,_,_,old,pub,init,run,beginning,loop,src⟩ := Feature.ready i c h ok mapped
  obtain ⟨v,last,done⟩ := IsaExit.run (i.plan h) src
  have path := Replay.Program.chain run last
  have keep : Feature.Preserved s.mem v.mem := Feature.preserved beginning loop done
  have first : KernelFields.Initial v.mem := by
    intro a n val field
    exact keep (i.fieldsAtExtension c h ok old field) (by cases field <;> decide +kernel)
  have ready := Feature.beforeLog (v := v) keep old.report init done.space done.sp done.gp done.flag
  obtain ⟨u,head,live,kept⟩ := Processors.fromSelectionKeep (i.plan h) h.prefer ready
  have shape := (runShape path).trans (runShape old.reached)
  obtain ⟨xs,tail,entry,view,rev⟩ := i.cpuView (s := v) done.space.sep
    (keep.published pub old.space.sep (Reserve.top ok)) shape live kept (Reserve.top ok)
  have published : Node.PublishedFrom pa dt (Snapshot.data pa dt img tail) img := ⟨tail,rfl⟩
  obtain ⟨_,t,exec,args,ys,mem⟩ := c.route.run (i.plan h) ok mapped published entry c.cpus
  have localView : View.simulation.holds ⟨u.regs,Select.mem xs pa dt img tail⟩ u := ⟨rfl,view⟩
  obtain ⟨_,body,rel⟩ := View.simulation.run localView exec
  refine ⟨_,_,Replay.Program.chain old.reached (Replay.Program.chain path
      (Replay.Program.chain head body)),args.simulate View.simulation rel,?_⟩
  intro a n val field
  have loaded := View.simulation.word rev (kept.keep (first field)
    (by cases field <;> decide +kernel) (by cases field <;> decide +kernel)
    (by cases field <;> decide +kernel))
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a n ≠ true :=
    by cases field <;> decide +kernel
  apply View.simulation.word rel.2
  rw [mem]
  exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp loaded)

end M0.Runtime.Input
