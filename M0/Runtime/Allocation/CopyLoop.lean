import M0.Runtime.Allocation.CopyStep

/-! Iteration of the actual five-instruction loop. This argument uses
the loaded source value at each step and preserves the previous words
of the destination. It does not require a precomputed byte array. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

def Readable (m : Memory) (a : PAddr) := ∀ i < 512, Has m (wordAt a i) 8

theorem Shape.readable {m t : Memory} {a : PAddr} (h : Shape m t) (r : Readable m a) :
    Readable t a := fun i hi => h.has (r i hi)

variable {b : BootConfig} {m : Memory} {d : PAddr} {r : RegMap} {i : Nat}

theorem copyPrefix {allowHigh : Bool} (p : Plan b allowHigh) (q : Page b d) (h : CopyRegs d 0 r)
    (src : Readable m sourcePA) (dest : Readable m d) (hi : i ≤ 512) :
    ∃ t : State, program.run b.ram copyPC ⟨r,m⟩ i =
        some ((if i < 512 then copyPC else copyExit), t) ∧
      CopyRegs d i t.regs ∧ Keeps r t.regs ∧ Copied m t.mem d i := by
  induction i with
  | zero => exact ⟨⟨r,m⟩, rfl, h, .refl _, .initial _ _⟩
  | succ i ih =>
    have more : i < 512 := hi
    obtain ⟨⟨s,u⟩, run, regs, keep, copied⟩ := ih (Nat.le_of_lt more)
    rw [ite_eq_left more] at run
    obtain ⟨v,hv⟩ := src i more
    have word := copied.source p q.low more hv
    have chunk := dest i more
    have body := copyStep p q more regs word (copied.has chunk)
    refine ⟨⟨moved s v,put (wordAt d i) 8 v u⟩, ?_, regs.moved v,
      keep.trans (movedKeeps s v), copied.step q more chunk hv⟩
    change program.run b.ram copyPC ⟨r,m⟩ (i+1) = _
    rw [Replay.Program.run_add, run, Option.bind_some]
    exact (first body (by rfl))

theorem copyAll {allowHigh : Bool} (p : Plan b allowHigh) (q : Page b d) (h : CopyRegs d 0 r)
    (src : Readable m sourcePA) (dest : Readable m d) :
    ∃ t : State, program.run b.ram copyPC ⟨r,m⟩ 512 = some (copyExit,t) ∧
      CopyRegs d 512 t.regs ∧ Keeps r t.regs ∧ Copied m t.mem d 512 :=
  copyPrefix p q h src dest (Nat.le_refl _)

end M0.Runtime.Allocation
