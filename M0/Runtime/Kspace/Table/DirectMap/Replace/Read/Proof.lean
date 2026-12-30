import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Select

/-! The final load borrows the index calculated from the guard. The
caller still owns the complete page with its original contents. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte va : PAddr} {d i : Nat}

def prepared (s : State) (a limit base : PAddr) (va : PAddr := direct 0)
    (i : Nat := Check.idx limit) :=
  readyToLoad (fetched (located s limit base) a va) a limit va i

theorem prepareRunAt (h : Ready s a limit d base va)
    (bits : Check.shiftedAt limit va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    Early.run entry s (setup ++ select) imageBank = some (loadPC,prepared s a limit base va i) :=
  Early.run_chain (setupRun h) (selectRunAt (s := fetched (located s limit base) a va)
    (limit := limit) (a := a) rfl rfl rfl h.aligned bits small)

theorem prepareRun (h : Ready s a limit d base) :
    Early.run entry s (setup ++ select) imageBank = some (loadPC,prepared s a limit base) :=
  prepareRunAt h (Check.masked limit) (within limit)

theorem loadRunAt (f : Bytes) (region : Memset.Region bank a 4096)
    (ptr : s.regs.get 11 = wordAt (direct a) i) (small : i < 512) :
    Early.run loadPC (Memset.lend s a 4096 f) load bank = some (exitPC,
      Memset.lend (s.set 11 (Table.Enter.selected f i)) a 4096 f) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref (Table.Enter.loaded region small s.mem f) (by exact ptr)]
  rfl

theorem loadRun (f : Bytes) (region : Memset.Region bank a 4096)
    (ptr : s.regs.get 11 = wordAt (direct a) (Check.idx limit)) :
    Early.run loadPC (Memset.lend s a 4096 f) load bank = some (exitPC,
      Memset.lend (s.set 11 (Table.Enter.selected f (Check.idx limit))) a 4096 f) :=
  loadRunAt f region ptr (within limit)

theorem post (s : State) (a limit base pte : PAddr) (d : Nat)
    (va : PAddr := direct 0) (i : Nat := Check.idx limit) :
    Post s ((prepared s a limit base va i).set 11 pte) limit d pte base va i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hk
  simp only [prepared,readyToLoad,addressed,indexed,shifted,scaled,located,fetched,
    State.set,RegMap.get,RegMap.set,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,
    ite_eq_right h₃,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₆,ite_eq_right h₇]

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
