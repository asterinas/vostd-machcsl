import M0.Runtime.FrameAllocator.PushFront.More.Head

/-! Follow the old head with the descriptor translation and install
the new links without touching the old list's tail. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {prev id len total tail : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)

include hc bank

theorem front (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va lo j) (Slot.pa b lo j))
    (prior : Claim.Dynamic cpu cfg K (Slot.va prev 1) (Slot.pa b prev 1))
    (h : Ready b r s lo k prev id len total tail)
    (nz : Unused.cursor prev ≠ 0) (sep : apart (Slot.pa b lo 7) 8 (Slot.pa b prev 1) 8) :
    Binary.path phys K cpu cfg entry (s.own cpu)
      (headRows ++ tagRows true ++ extra ++ code replace ++ linkRows) countPC
      ((installed b lo k prev id s).own cpu) := by
  let t := checked s k id (Unused.cursor prev)
  have read := checkAt (assigned := true) cpu hc bank access (dyn 2 (by decide))
    h.small h.set h.cursor h.owned.order h.list.id h.list.head h.nonzero
  have tag := Insertion.tagAt cpu hc access (u := t) (p := tagPC true) (tag := tagRow true)
    (tailPC := goPC true) (dyn 7 (by decide)) h.cursor rfl ⟨_,h.owned.tag⟩ rfl
    (by decide +kernel) rfl
  have cond : bcond .BNE (Unused.cursor prev) 0 = true := by
    have ne : Unused.cursor prev ≠ 0#64 := nz
    simp [bcond,ne]
  have go := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (goAssigned (t := t) (b := b) (lo := lo) (id := id) (k := k) rfl cond)
  have old : Word (oldHead b lo k prev id s).mem (Slot.pa b prev 1) 8 0 :=
    other h.list.prev sep id
  have peek := Enlist.load cpu hc access (s := oldHead b lo k prev id s)
    prior priorPC priorRow 11 12 8 0 rfl old
  have write := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (headRun h nz)
  have room : Has (newHead b lo k prev id s).mem (Slot.pa b prev 1) 8 :=
    (show Has (oldHead b lo k prev id s).mem (Slot.pa b prev 1) 8 from ⟨_,old⟩).put _ _ _
  have edit := Fill.store cpu hc access (s := newHead b lo k prev id s)
    prior editPC editRow 11 9 8 (Unused.cursor lo) rfl h.cursor room
  have jump := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (jumpRun (update b lo k prev id s))
  have change := updated b lo k prev id s
  have install := linkAt (u := update b lo k prev id s) (target := Unused.cursor prev)
    cpu hc access dyn h.cursor rfl rfl (change.has ⟨_,h.owned.first⟩) (change.has ⟨_,h.owned.second⟩)
  have trace := (((read.append (tag.append go)).append (peek.append write)).append
    (edit.append jump)).append install
  apply Replay.Program.embedTransition trace
  intro x mem
  simpa only [tagRows,extra,code,List.map_append,List.mem_append,or_assoc,or_left_comm,or_comm]
    using mem

end M0.Runtime.FrameAllocator.PushFront.More
