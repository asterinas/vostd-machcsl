import M0.Code.Advance
import M0.Runtime.FrameAllocator.Choose.Count

/-! Compare the two bounds exactly as the unsigned branch does.
The smaller address order skips the move, and ties use the size
order. The linked proof covers both routes. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {s : State} {lo bytes : PAddr} {first : Bool}

def countBytes (bytes : PAddr) := Buddy.byteCount (~~~stage bytes 6)

def compared (s : State) (lo bytes : PAddr) :=
  let u := ((s.set 10 (lo.ctz + Buddy.bias)).set 13 (countBytes bytes >>> 56)).set 12 (Buddy.bias + 11)
  (u.set 12 (Buddy.addressOrder lo)).set 10 (Buddy.sizeOrder bytes)

theorem ordersRun (loop : Split.Loop s first lo bytes) (ctz : s.regs.get 10 = lo.ctz)
    (counted : s.regs.get 12 = countBytes bytes) :
    Early.run orderPC s orders imageBank = some (branchPC,compared s lo bytes) := by
  have bias : s.regs.get 10 + s.regs.get 21 = lo.ctz + Buddy.bias := by rw [ctz,loop.bias]
  have high : s.regs.get 12 >>> 56 = countBytes bytes >>> 56 := by rw [counted]
  have low : s.regs.get 21 + 11 = Buddy.bias + 11 := by rw [loop.bias]
  apply Instruction.link (ops :=
    [⟨orderPC,(rv_next% orderPC [1]),.core (.simple (.add 10 10 21))⟩,
     ⟨(rv_next% orderPC [1]),(rv_next% orderPC [2]),.core (.simple (.srli 13 12 56))⟩,
     ⟨(rv_next% orderPC [2]),(rv_next% orderPC [3]),.core (.simple (.addi 12 21 11))⟩,
     ⟨(rv_next% orderPC [3]),(rv_next% orderPC [4]),.core (.simple (.and 12 12 10))⟩,
     ⟨(rv_next% orderPC [4]),branchPC,.alu 10 (.xori 13 63)⟩]) (by kernel_rfl)
  erw [Segment.add (lo.ctz + Buddy.bias) (by exact bias),
    Segment.shr (countBytes bytes >>> 56) (by exact high),
    Steps.addi (Buddy.bias + 11) (by exact low),Segment.mask (Buddy.addressOrder lo),
    Steps.alu (Buddy.sizeOrder bytes)]
  rfl

theorem smaller (loop : Split.Loop s first lo bytes) (range : Buddy.Range lo bytes)
    (addr : s.regs.get 12 = Buddy.addressOrder lo) (size : s.regs.get 10 = Buddy.sizeOrder bytes) :
    ∃ t, Route (test ++ move) branchPC s exitPC t ∧ Post s t first lo bytes := by
  let lt := (Buddy.addressOrder lo).ult (Buddy.sizeOrder bytes)
  have cond : bcond .BLTU (s.regs.get 12) (s.regs.get 10) = lt := by rw [addr,size]; rfl
  have step : Early.run branchPC s test imageBank =
      some ((if lt then exitPC else movePC),s) := by
    apply Instruction.link (ops :=
      [⟨branchPC,movePC,.core (.simple (.branch .BLTU 12 10 6))⟩]) (by kernel_rfl)
    erw [PadIntegral.branch (dest := exitPC) lt (by decide +kernel) cond (by kernel_rfl)]
    rfl
  have result : BitVec.ofNat 64 (Buddy.order lo bytes) = Buddy.pick lo bytes := by
    rw [← range.pick_eq,BitVec.ofNat_toNat]
    simp
  rw [Buddy.pick] at result
  by_cases h : lt = true
  · rw [ite_eq_left h] at step result
    exact ⟨s,(Route.exactRun step).left move,loop,addr.trans result.symm,rfl⟩
  rw [ite_eq_right h] at step result
  have copy : Early.run movePC s move imageBank = some (exitPC,s.set 12 (s.regs.get 10)) := by
    apply Instruction.link (ops := [⟨movePC,exitPC,.core (.simple (.add 12 0 10))⟩]) (by kernel_rfl)
    erw [PadIntegral.move (s.regs.get 10)]
    rfl
  exact ⟨_,(Route.exactRun step).append (.exactRun copy),scratch loop,size.trans result.symm,rfl⟩

theorem pairLoop (h : Split.Loop s first lo bytes) (i : Nat) :
    Split.Loop (pair s bytes i) first lo bytes :=
  scratch (scratch (h))

theorem spreadLoop (h : Split.Loop s first lo bytes) :
    Split.Loop (spreadState s bytes) first lo bytes :=
  pairLoop (pairLoop (pairLoop (pairLoop (pairLoop (pairLoop (scratch h) 0) 1) 2) 3) 4) 5

theorem countLoop (h : Split.Loop s first lo bytes) (x : PAddr) :
    Split.Loop (countState s x) first lo bytes := by
  iterate 12 refine scratch ?_
  exact h

theorem compareLoop (h : Split.Loop s first lo bytes) :
    Split.Loop (compared s lo bytes) first lo bytes := by
  iterate 5 refine scratch ?_
  exact h

theorem execute (h : Ready s first lo bytes) :
    ∃ t, Route sites entry s exitPC t ∧ Post s t first lo bytes := by
  obtain ⟨u,route,loop,ctz,mem⟩ := addressRoute h
  have a := spreadLoop loop
  have b := countLoop a (stage bytes 6)
  have c := compareLoop b
  obtain ⟨t,finish,post⟩ := smaller c h.range rfl rfl
  have run := (((route.append (.exactRun (spreadRun loop.size))).append
    (.exactRun (countRun a (x := stage bytes 6) rfl))).append
    (.exactRun (ordersRun b ctz rfl))).append finish
  exact ⟨t,run,post.loop,post.index,post.mem.trans mem⟩

end M0.Runtime.FrameAllocator.Choose
