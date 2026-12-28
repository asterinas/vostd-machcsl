import M0.Runtime.Metadata.Borrow.First
import M0.Safety.Certified

/-! The first borrower receives an unlocked, empty page-table cell.
The two mutable fields come from the cleared BSS. The dismiss flag is
the low byte of the CPU-local template word already checked in the ELF.
All three values are carried through the same certified run. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reloc Geometry Metadata.Borrow Report

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Metadata.Borrow.FirstCells

variable {m t : Memory} {b : BootConfig}

theorem simulate (h : FirstCells m) (R : Simulation) (rel : R.rel m t) : FirstCells t :=
  h.move fun _ word => R.word rel word

/-- To recover a word from the smaller memory view, use the coverage
in that view and uniqueness of reads in the larger memory. -/
theorem project (h : FirstCells t) (space : Space b m) (rel : View.simulation.rel m t) :
    FirstCells m := by
  apply h.move
  intro a k cell old
  have read : Has m a k := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hasInside space.bss (by unfold View.Interval.inside; decide +kernel)
    · exact hasInside space.data (by unfold View.Interval.inside; decide +kernel)
    exact hasInside space.bss (by unfold View.Interval.inside; decide +kernel)
  obtain ⟨x,word⟩ := read
  have eq : x = 0 := (Prod.mk.inj (Option.some.inj ((View.simulation.word rel word).symm.trans old))).1
  exact eq ▸ word

theorem probe (h : FirstCells m) (keep : Feature.Preserved m t) : FirstCells t := by
  apply h.move
  intro a k cell old
  apply keep old
  rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem selection (h : FirstCells m) (keep : Processors.Preserved m t) : FirstCells t := by
  apply h.move
  intro a k cell old
  have safe : Geometry.Selection.Stable a k ∧ Log.Away a k ∧ Processors.base.toNat+104 ≤ a.toNat := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact keep.keep old safe.1 safe.2.1 safe.2.2

private theorem terminalAfter {bank : RamBank} {start s t : State} {n m : Nat}
    (left : program.run bank KA.nodeFind start n = some (KA.fmtWrite,s))
    (right : program.run bank KA.nodeFind start m = some (KA.fmtWrite,t)) (le : n ≤ m) :
    s = t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Replay.Program.run_add,left,Option.bind_some] at right
  cases d with
  | zero => exact (Prod.mk.inj (Option.some.inj right)).2
  | succ d =>
    simp only [Replay.Program.run,Replay.Program.step,terminal,Option.bind_none] at right
    contradiction

theorem terminalEq {bank : RamBank} {start s t : State} {n m : Nat}
    (left : program.run bank KA.nodeFind start n = some (KA.fmtWrite,s))
    (right : program.run bank KA.nodeFind start m = some (KA.fmtWrite,t)) : s = t := by
  rcases Nat.le_total n m with le|le
  · exact terminalAfter left right le
  exact (terminalAfter right left le).symm

end Metadata.Borrow.FirstCells

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

private theorem firstSeed (h : Suitable i.config) (image : Globals.imageOK img = true) (st : Bytes) :
    FirstCells (Args.memory i img st) := by
  have sep := Args.sep i img h st
  have bss := Args.span i img (st := st) (Span.mk Bss.startPA Tail.beforeOnce (fun _ => 0))
    (List.mem_of_getElem? (i := 9) rfl)
  have elf := Args.span i img (st := st) (Globals.data img) (List.mem_of_getElem? (i := 10) rfl)
  constructor
  · rw [View.field sep bss (by decide +kernel)]
    decide +kernel
  · have hit : (Span.mk Tail.dataPA Tail.dataSize (fun _ => 0)).covers 0x8028b820 1 = true :=
      by decide +kernel
    rw [View.field sep elf hit]
    simp only [Globals.imageOK,Bool.and_eq_true,beq_iff_eq] at image
    have offset := image.1.1.2
    rw [show wordAt sourcePA 131 = 0x8028b820 by decide +kernel] at offset
    unfold Span.read at offset ⊢
    apply read_word
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [← nth_read (Globals.data img).bytes ((Globals.data img).offset 0x8028b820) 8 0
      (by decide),offset]
    rfl
  rw [View.field sep bss (by decide +kernel)]
  decide +kernel

private theorem firstAtExtension (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true)
    {s : State} (old : i.AtExtension img c.regionCount s) : FirstCells s.mem := by
  obtain ⟨t,st,d,_,keep⟩ := i.extensionFrame h ok (i.mappedOfSuitable h)
    c.header c.chosen c.ram c.tables
  have eq : s = t := (Prod.mk.inj (Option.some.inj (old.reached.symm.trans d.reached))).2
  subst s
  apply (i.firstSeed h c.globals st).move
  intro a n cell word
  apply keep word
  rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

/-- The selector publishes its fields and the CPU walk changes only
the stack in its canonical memory view. -/
private theorem firstAtCall (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true) :
    ∃ n t, program.run i.config.ram KA.nodeFind (i.commonStart img) n =
      some (Allocation.invoke,t) ∧ Metadata.Arguments i.config t ∧ FirstCells t.mem := by
  have mapped := i.mappedOfSuitable h
  obtain ⟨s,_,_,old,pub,init,run,beginning,loop,src⟩ := Feature.ready i c h ok mapped
  obtain ⟨v,last,done⟩ := IsaExit.run (i.plan h) src
  have path := Replay.Program.chain run last
  have keep : Feature.Preserved s.mem v.mem := Feature.preserved beginning loop done
  have cells := (i.firstAtExtension c h ok old).probe keep
  obtain ⟨v',r,st,rest,run',ready,rel⟩ :=
    Feature.reached old init pub (Reserve.top ok) path keep done
  have eq : v' = v := (Prod.mk.inj (Option.some.inj (run'.symm.trans path))).2
  subst v'
  have before := cells.project ready.source.space rel.2
  obtain ⟨u,head,live,kept⟩ := Processors.fromSelectionKeep (i.plan h) h.prefer ready
  obtain ⟨xs,tail,entry,view⟩ := Select.rebuild live kept ready.source.space.sep (Reserve.top ok)
  have atCpus := (before.selection kept).project entry.data.space view
  have published : Node.PublishedFrom pa dt (Snapshot.data pa dt img tail) img := ⟨tail,rfl⟩
  obtain ⟨_,t,exec,args,ys,mem⟩ := c.route.run (i.plan h) ok mapped published entry c.cpus
  have after : FirstCells t.mem := by
    rw [mem]
    exact atCpus.newStack ys
  have localView : View.simulation.holds
      ⟨u.regs,Select.mem xs pa dt img tail⟩ u := ⟨rfl,view⟩
  obtain ⟨_,body,rel₁⟩ := View.simulation.run localView exec
  obtain ⟨_,suffix,rel₂⟩ := View.simulation.run rel (Replay.Program.chain head body)
  exact ⟨_,_,Replay.Program.chain old.reached (Replay.Program.chain path suffix),
    (args.simulate View.simulation rel₁).simulate View.simulation rel₂,
    (after.simulate View.simulation rel₁.2).simulate View.simulation rel₂.2⟩

/-- The terminal PC in the boot program determines the same memory
even when the caller does not retain the block count of each phase. -/
theorem firstAtFormat (c : Certificate img dt i.config.harts) (h : Suitable i.config)
    (ok : i.tailOK img = true) {n : Nat} {t : State}
    (initial : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (KA.fmtWrite,t)) : FirstCells t.mem := by
  have p := i.plan h
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ p.layout
  obtain ⟨_,_,exec,args,cells⟩ := i.firstAtCall c h ok
  obtain ⟨_,first,rel⟩ := R.run start exec
  have space : Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    spaceTail i img k _ _ _ (i.separatedStart k img p.end_le)
  have mapped : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h)
  obtain ⟨_,last,_,_,keep⟩ := Metadata.completeRetaining p (i.linearBound p mapped)
    (space.transport (runShape first)) (args.simulate R rel)
  rw [FirstCells.terminalEq initial (Replay.Program.chain first last)]
  apply (cells.simulate R rel.2).move
  intro a j cell word
  apply keep word
  all_goals rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end Input
end M0.Runtime
