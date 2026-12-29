import M0.Runtime.Allocation.Memset.Loop

/-! Return to an arbitrary even link after clearing the complete range. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {a ra : PAddr} {bank : RamBank} {n : Nat} {m : Memory} {r : RegMap}

namespace Return

def result (a : PAddr) (n : Nat) (r : RegMap) := (r.set 12 0).set 14 (stop a n)

theorem done (p : Region bank a n) (h : Registers a n (n/8) r) (m : Memory) :
    program.step bank exitPC ⟨r,m⟩ =
      some ((rv_pc% KA.memset [29]), ⟨result a n r,m⟩) := by
  let rem := applyWord (· &&& ·) (r.get 12) 7
  have eq : program.step bank exitPC ⟨r,m⟩ =
      (Act.run (rv_pc% KA.memset [28]) (rv_pc% KA.memset [29])
        ⟨(r.set 12 rem).set 14 (applyWord (· + ·) (r.get 13) rem),m⟩
        (.core (.simple (.branch .BLTU 13 14 0x10))) bank).bind (suffixRun memset_at26 3 bank) := by
    unfold rem
    kernel_rfl
  have zero : rem = 0#64 := by
    unfold rem
    rw [applyWord_eq, h.len]
    exact Copy.lowBits p.lowBits
  rw [zero, applyWord_eq, BitVec.add_zero, h.stop] at eq
  have ok : bcond .BLTU ((result a n r).get 13) ((result a n r).get 14) = false := by
    change (r.get 13).ult (stop a n) = false
    rw [h.stop]
    simp [BitVec.ult]
  have hb := branch (pc := rv_pc% KA.memset [28]) (npc := rv_pc% KA.memset [29])
    (bank := bank) (m := m) (k := 0x10) ok
  refine eq.trans ?_
  exact congrArg (fun x => x.bind (suffixRun memset_at26 3 bank)) hb

theorem exit (bank : RamBank) (s : State) :
    program.step bank (rv_pc% KA.memset [29]) s = some ((rv_pc% KA.memset [37]),s) := by kernel_rfl

theorem ret (bank : RamBank) (m : Memory) (h : r.get 1 = ra) (even : jumpPc ra = ra) :
    program.step bank (rv_pc% KA.memset [37]) ⟨r,m⟩ = some (ra,⟨r,m⟩) := by
  change some (withWord (r.get 1) (fun x => jumpPc (x + 0#64)),State.mk r m) = _
  rw [withWord_eq,BitVec.add_zero,h,even]

theorem run (p : Region bank a n) (h : Registers a n (n/8) r) (m : Memory)
    (link : r.get 1 = ra) (even : jumpPc ra = ra) :
    Trace bank exitPC ⟨r,m⟩ 3 ra ⟨result a n r,m⟩ ∧ Preserves r (result a n r) :=
  ⟨.append (.step .done (done p h m)) (.append (.step .exit (exit _ _))
    (.step .ret (ret _ _ (show (result a n r).get 1 = ra from link) even))),
    (Preserves.write 12 0).trans (.write 14 _)⟩

end Return

theorem run (p : Region bank a n) (h : Args r a ra n)
    (even : jumpPc ra = ra) (cells : Space m a n) :
    ∃ t : State, Trace bank fillStart ⟨r,m⟩ (4 + n/8 + 3) ra t ∧
      Preserves r t.regs ∧ Cleared a n m t.mem (n/8) := by
  obtain ⟨enter,start,keep⟩ := Entry.run p h m
  obtain ⟨⟨s,u⟩,run,regs,preserved,cleared⟩ := Loop.run p start cells (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at run
  have same := keep.trans preserved
  obtain ⟨ret,last⟩ := Return.run p regs u ((same 1 (by decide)).trans h.link) even
  exact ⟨⟨Return.result a n s,u⟩,.append (.append enter run) ret,same.trans last,cleared⟩

end M0.Runtime.Allocation.Memset
