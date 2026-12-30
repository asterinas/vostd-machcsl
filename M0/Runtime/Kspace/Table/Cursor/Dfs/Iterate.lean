import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Link

/-! One loop for skipped and recursively visited entries. The callback
consumes one slot, keeping the index registers until the back-edge.
Its page resources and logical invariant may both vary with the index. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Iterate
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}


variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (sites : Binary.Code) (resource : Nat → IProp GF) (Inv : Nat → State → Prop)
    (visit : ∀ {j u}, r.first ≤ j → Step.Ready u a r j → Inv j u →
      ∃ v, Binary.path phys K cpu cfg Read.entry iprop(u.own cpu ∗ resource j)
        sites Step.entry iprop(v.own cpu ∗ resource (j+1)) ∧
        Step.Ready v a r j ∧ Inv (j+1) v)
    (step : ∀ {j v w}, Inv (j+1) v → Step.Post v w a r j → Inv (j+1) w)
    (ready : Step.Ready s a r i) (lo : r.first ≤ i) (init : Inv i s) :
    ∃ t, Binary.path phys K cpu cfg Read.entry iprop(s.own cpu ∗ resource i)
      (sites ++ Step.rows) Start.returnPC iprop(t.own cpu ∗ resource r.stop) ∧
      Step.Point t a r r.stop ∧ Inv r.stop t := by
  have pos := ready.more
  generalize eq : r.stop - (i + 1) = fuel
  induction fuel generalizing i s with
  | zero =>
    have last : i + 1 = r.stop := by omega
    obtain ⟨u,first,mid,inv⟩ := visit lo ready init
    obtain ⟨v,advance,out⟩ := Step.run cpu hc image access mid
    rw [Step.exitPC,ite_eq_left last] at advance
    have path := first.append (advance.frame (resource (i+1)))
    have data := And.intro out.toPoint (step inv out)
    rw [last] at data path
    exact ⟨_,path,data⟩
  | succ n ih =>
    have more : i+1 < r.stop := by omega
    obtain ⟨u,first,mid,inv⟩ := visit lo ready init
    obtain ⟨v,advance,out⟩ := Step.run cpu hc image access mid
    rw [Step.exitPC,ite_eq_right (Nat.ne_of_lt more)] at advance
    have path := first.append (advance.frame (resource (i+1)))
    obtain ⟨w,rest,data⟩ := ih (i := i+1) (s := v) ⟨out.toPoint,more,ready.limit⟩
      (by omega) (step inv out) more (by omega)
    exact ⟨_,Replay.Program.embedTransition (path.append rest)
      (fun _ hit => (List.mem_append.mp hit).elim id id),data⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Iterate
