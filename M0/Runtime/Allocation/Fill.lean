import M0.Runtime.Allocation.FillLoop

/-! The last partial-byte branch of memset is skipped because the
allocation is page rounded. The full run returns to copy_bsp_for_ap
with every table slot zero, including all page-padding slots. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

variable {b : BootConfig} {r : RegMap} {m : Memory}

namespace FillReturn

def result (b : BootConfig) (r : RegMap) := (r.set 12 0).set 14 (stop b)

theorem done {allowHigh : Bool} (p : Plan b allowHigh) (h : FillRegs b (wordCount b) r) (m : Memory) :
    program.step b.ram fillExit ⟨r,m⟩ =
      some (fillStart + 0x5a, ⟨result b r,m⟩) := by
  let rem := applyWord (· &&& ·) (r.get 12) 7
  have eq : program.step b.ram fillExit ⟨r,m⟩ =
      (Act.run (fillStart+0x56) (fillStart+0x5a)
        ⟨(r.set 12 rem).set 14 (applyWord (· + ·) (r.get 13) rem),m⟩
        (.core (.simple (.branch .BLTU 13 14 0x10))) b.ram).bind (suffixRun b665 3 b.ram) := by
    unfold rem
    kernel_rfl
  have zero : rem = 0#64 := by
    unfold rem
    rw [applyWord_eq, h.len]
    exact Copy.lowBits p.aligned
  rw [zero, applyWord_eq, BitVec.add_zero, h.stop] at eq
  have ok : bcond .BLTU ((result b r).get 13) ((result b r).get 14) = false := by
    change (r.get 13).ult (stop b) = false
    rw [h.stop]
    simp [BitVec.ult]
  have hb := branch (pc := fillStart+0x56) (npc := fillStart+0x5a)
    (bank := b.ram) (m := m) (k := 0x10) ok
  refine eq.trans ?_
  exact congrArg (fun x => x.bind (suffixRun b665 3 b.ram)) hb

theorem exit (bank : RamBank) (s : State) :
    program.step bank (fillStart + 0x5a) s = some (fillStart + 0x70,s) := by kernel_rfl

theorem ret (bank : RamBank) (m : Memory) (h : r.get 1 = fillLink) :
    program.step bank (fillStart + 0x70) ⟨r,m⟩ = some (fillLink, ⟨r,m⟩) := by
  have eq : program.step bank (fillStart + 0x70) ⟨r.set 1 fillLink,m⟩ =
      some (fillLink, ⟨r.set 1 fillLink,m⟩) := by kernel_rfl
  rw [set_known _ _ _ h] at eq
  exact eq

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (h : FillRegs b (wordCount b) r) (m : Memory) :
    program.run b.ram fillExit ⟨r,m⟩ 3 = some (fillLink, ⟨result b r,m⟩) ∧
      FillLive b (result b r) ∧ (result b r).get 3 = r.get 3 := by
  have link : (result b r).get 1 = fillLink := h.link
  exact ⟨first (done p h m) (first (exit _ _) (first (ret _ _ link) rfl)),
    ⟨⟨h.sp,h.count,h.page,h.todo⟩,h.link,h.tablePtr,h.linear⟩, rfl⟩

end FillReturn

theorem fill {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (limit : copiesStart b ≤ linearLimit)
    (h : FillArgs b r) (cells : TableSpace b m) :
    ∃ t : State, program.run b.ram fillStart ⟨r,m⟩ (4 + wordCount b + 3) =
        some (fillLink,t) ∧ FillLive b t.regs ∧ t.regs.get 3 = r.get 3 ∧
      Cleared b m t.mem (wordCount b) := by
  obtain ⟨enter, start, gp⟩ := FillEntry.run p multi limit h m
  obtain ⟨⟨s,u⟩, run, regs, gp', cleared⟩ := FillLoop.run p multi limit start cells (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at run
  obtain ⟨ret, live, gp''⟩ := FillReturn.run p regs u
  exact ⟨⟨FillReturn.result b s,u⟩, transfer (transfer enter run) ret, live,
    gp''.trans (gp'.trans gp), cleared⟩

end M0.Runtime.Allocation
