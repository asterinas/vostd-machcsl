import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Limits
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Range
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Inspect

/-! The prologue saves the caller's frame, reads the live level
and spills the PPN mask below the saved register area. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}


def entered (s : State) (a : PAddr) (d : Nat) (r : Slice) :=
  spilled (masked (bounded (located (indexed s a r) a r.first) r)) d

def result (s : State) (a : PAddr) (d : Nat) (r : Slice) :=
  entered (rounded (divided (shifted s d a r) r) r) a d r

theorem enterRun (valid : r.Valid) (room : Room d) (aligned : a.toNat % 4096 = 0)
    (node : s.regs.get 21 = Slot.va a 0) (stack : s.regs.get 2 = sp d)
    (stride : s.regs.get 22 = r.depth.word) (first : s.regs.get 11 = Enter.ord r.first)
    (stop : s.regs.get 10 = Enter.ord r.stop) (start : s.regs.get 13 = r.base)
    (space : Walk.StackSpace s.mem) :
    Early.run indexPC s enterSites imageBank = some (exitPC,entered s a d r) := by
  have hi := Slice.indices valid
  have idx := indexRun node stride first
  have addr := baseRun (s := indexed s a r) (i := r.first) aligned (by omega) rfl first rfl
  have bound := limitsRun (s := located (indexed s a r) a r.first) valid rfl first stop rfl rfl start
  refine Early.run_chain (Early.run_chain (Early.run_chain idx addr) bound) ?_
  exact Early.run_chain (maskRun _) (spillRun room stack space rfl rfl)

theorem afterRun (h : Ready b s a d r) :
    Early.run offsetPC (shifted s d a r) (rangeSites ++ enterSites) imageBank =
      some (exitPC,result s a d r) := by
  refine Early.run_chain (rangeRun (s := shifted s d a r) h.valid h.high h.base rfl rfl rfl) ?_
  exact enterRun h.valid h.room h.frame.aligned rfl rfl rfl rfl rfl h.base
    (fun ok => (h.room.pushEdit s).has (h.space ok))

theorem post (h : Ready b s a d r) (p : Plan b) : Post b s (result s a d r) a d r := by
  have edit := Writes.store (pushed s d).mem (physical (sp d + 8)) 8 ppnMask
  have hi := h.room.top
  have at8 : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-128+8) := (h.room.slot 8).2
  have before := h.room.beginAt
  have lo := h.room.lower
  have all : Writes s.mem (result s a d r).mem (physical (sp d)) 128 :=
    (h.room.pushEdit s).trans (edit.widen (by omega) (by omega))
  have save : Callee.Frame.Saved bytes (sp d) s.regs (pushed s d).mem :=
    Callee.Frame.saved h.space h.room.layout
  have slot := (h.room.slot 8).1
  refine ⟨rfl,rfl,rfl,?saved,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨slot.1,same ((h.room.pushEdit s).has (h.space slot.2)) ppnMask⟩,
    rfl,rfl,rfl,rfl,keepLevel h.input p all,fun ok => all.has (h.space ok),all⟩
  intro c hit
  have ok := save c hit
  have bound := of_decide_eq_true (List.all_eq_true.mp h.room.layout.bounds _
    (List.mem_map_of_mem hit))
  exact ⟨ok.1,edit.keep ok.2 (.inl (Nat.le_trans (by omega) bound.1))⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
