import M0.DeviceTree.Ascii.Lead

/-! Total scan over finite ASCII slices with arbitrary alignment. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

variable {bank : RamBank} {r : RegMap} {m : Memory} {p : PAddr} {i n : Nat}

theorem skipOne (text : Text bank m p n) (h : Cursor r p n i) (hi : i < n) (st : Bytes) :
    program.run bank skipPC (frame r st m) 1 =
      some (if i+1 < n then leadPC else resultPC,frame (r.set 13 (idx (i+1))) st m) := by
  let t := r.set 13 (idx (i+1))
  have hn := text.small
  have hc : bcond .BGEU (t.get 13) (t.get 12) = !decide (i+1 < n) := by
    change (!(idx (i+1)).ult (r.get 12)) = _
    rw [h.size,ult (by omega) hn]
  rw [one Blocks.fromUtf8_at41]
  simp only [sites,Blocks.fromUtf8_at41,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [42]) 13 (applyWord (· + ·) (r.get 13) 1),applyWord_eq,h.pos,idx_succ]
  split
  · rename_i more
    rw [branch .BGEU 13 12 0x162 false leadPC (by rw [hc,decide_eq_true more]; rfl)]
    rfl
  rename_i endp
  rw [branch .BGEU 13 12 0x162 true resultPC (by rw [hc,decide_eq_false endp]; rfl)]
  rfl

theorem loop {r : RegMap} {i : Nat} (text : Text bank m p n) (h : Cursor r p n i)
    (hi : i < n) (st : Bytes) :
    ∃ blocks t, program.run bank leadPC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  obtain ⟨u,load,ku,inv⟩ := leading text h hi st
  obtain ⟨v,branch,kv,c⟩ := alignment bank inv st m
  have keep := ku.trans kv
  split at branch
  · obtain ⟨_,_,exec,rest⟩ := choose text c hi (by assumption) st
    exact ⟨_,_,Program.chain (Program.chain load branch) exec,keep.trans rest⟩
  have move := skipOne text c hi st
  have endKeep : Kept r (v.set 13 (idx (i+1))) := keep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  split at move
  · have inc : Cursor (v.set 13 (idx (i+1))) p n (i+1) := ⟨c.ptr,c.size,rfl,c.start,c.stop,c.last⟩
    obtain ⟨_,_,exec,rest⟩ := loop text inc (by assumption) st
    exact ⟨_,_,Program.chain (Program.chain (Program.chain load branch) move) exec,endKeep.trans rest⟩
  exact ⟨_,_,Program.chain (Program.chain load branch) move,endKeep⟩
termination_by n - i
decreasing_by omega

end M0.Runtime.Ascii
