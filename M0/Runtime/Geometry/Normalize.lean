import M0.Runtime.Geometry.Buffers

/-! End-to-end execution of the normalization body, including both
memcpy calls. The returned table is a byte-for-byte copy of the
merger's output and encodes the six computed regions. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize M0.Runtime.View
open M0.Runtime.Allocation

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def high : Interval := ⟨initStackPA.toNat,initStackSize⟩
def outputSpan (xs : Bytes) : Span := ⟨phys Collect.output,0x3008,xs⟩
def Outside (a : PAddr) (n : Nat) :=
  Alignment.Stable a n ∧ Buffers.Stable a n ∧ Stable a n ∧
    apart (phys Collect.output) 0x3008 a n
instance (a : PAddr) (n : Nat) : Decidable (Outside a n) := by unfold Outside apart; infer_instance

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = sp
  gp : bootGP t.regs
  ra : Report.Word t.mem (phys bound + 0x40) 8 (entry+0x45e)
  table : ∃ xs, hasSpan t.mem (outputSpan xs) ∧ encodes xs (layoutFor b).regions
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Outside a n → Report.Word t.mem a n v

private theorem space {m : Memory} (lo : View.available m Buffers.deep)
    (hi : View.available m high) : Move.Site.result.call.Space m := by
  exact ⟨Buffers.inside lo (by unfold Interval.inside; decide +kernel),
    Buffers.inside hi (by unfold Interval.inside; decide +kernel)⟩

theorem execute {b : BootConfig} {s : State} (p : Plan b) (h : Alignment.Source b s)
    (lo : View.available s.mem Buffers.deep) (hi : View.available s.mem high) :
    ∃ t, program.run b.ram base s 3816 = some (afterMerge,t) ∧ Done b s.mem t := by
  obtain ⟨a,align,aligned⟩ := Alignment.run p.layout h
  have lo' : View.available a.mem Buffers.deep := by
    unfold View.available; rw [aligned.shape]; exact lo
  have sep' : View.separated a.mem := by unfold View.separated; rw [aligned.shape]; exact h.sep
  obtain ⟨u,fill,ready⟩ := Buffers.run p lo' sep' aligned
  obtain ⟨q,scan,merged⟩ := merge p.layout ready.source
  have sh := merged.shape.trans (ready.shape.trans aligned.shape)
  have args : Move.Site.result.call.Args q.regs :=
    ⟨merged.ready.1,merged.ready.2.1,merged.ready.2.2.1,merged.ready.2.2.2.1,merged.ready.2.2.2.2⟩
  have mem : Move.Site.result.call.Space q.mem := by
    unfold Move.Call.Space View.available
    rw [sh]
    exact space lo hi
  obtain ⟨t,copy,stack,keeps,moved⟩ := Move.Site.result.run p
    (mem.cells Move.Site.result.valid) args
  have trace : program.run b.ram base s 3816 = some (afterMerge,t) :=
    transfer align (transfer fill (transfer scan copy))
  have sep : View.separated q.mem := by unfold View.separated; rw [sh]; exact h.sep
  obtain ⟨xs,src,enc⟩ := merged.table
  have dst := moved.hasSpan (xs := xs) Move.Site.result.valid sep mem (runShape copy) src
  refine ⟨t,trace,stack,(keeps 3 (by decide)).trans merged.gp,?_,⟨xs,dst,enc⟩,runShape trace,?_⟩
  · exact moved.keep (merged.keep (ready.keep aligned.ra (by decide +kernel))
      (by decide +kernel)) (by unfold apart; decide +kernel)
  intro a n v old free
  exact moved.keep (merged.keep (ready.keep (aligned.keep old free.1) free.2.1) free.2.2.1)
    free.2.2.2

end M0.Runtime.Geometry.Normalize
