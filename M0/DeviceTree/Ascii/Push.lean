import M0.DeviceTree.Ascii.Frame

/-! Frame allocation, register spills, empty-slice test and successful
return payload for the linked from_utf8 function. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

variable {r : RegMap} {p : PAddr} {n sp out : Nat}

theorem push (c : Context) (a : Call r sp out p n) (small : n < 2^64)
    (st : Bytes) (m : Memory) :
    program.run c.bank KA.fromUtf8 (frame r st m) 1 =
      some (if n = 0 then resultPC else enterPC,frame (pushed r sp) (spill r st (sp-96)) m) := by
  have sub : applyWord (· + ·) (r.get 2) (-0x60) = Stack.addr (sp-96) := by
    rw [applyWord_eq,a.stack]
    exact Stack.minus a.low
  have h := a.alignSP
  have high := a.high
  have before := a.before
  have low := a.low
  have al : (sp-96) % 8 = 0 := by omega
  have e : (pushed r sp).get 2 = Stack.addr (sp-96) := rfl
  rw [one Blocks.fromUtf8_at0]
  simp only [sites,Blocks.fromUtf8_at0,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [1]) 2 (applyWord (· + ·) (r.get 2) (-0x60)), sub]
  change Early.run _ (frame (pushed r sp) st m) _ _ = _
  rw [saveAt c 2 8 (sp-96) 88 (rv_pc% KA.fromUtf8 [2]) e al (by omega),
      saveAt c 2 9 (sp-96) 80 (rv_pc% KA.fromUtf8 [3]) e al (by omega),
      saveAt c 2 18 (sp-96) 72 (rv_pc% KA.fromUtf8 [4]) e al (by omega),
      saveAt c 2 19 (sp-96) 64 (rv_pc% KA.fromUtf8 [5]) e al (by omega),
      saveAt c 2 20 (sp-96) 56 (rv_pc% KA.fromUtf8 [6]) e al (by omega),
      saveAt c 2 21 (sp-96) 48 (rv_pc% KA.fromUtf8 [7]) e al (by omega),
      saveAt c 2 22 (sp-96) 40 (rv_pc% KA.fromUtf8 [8]) e al (by omega),
      saveAt c 2 23 (sp-96) 32 (rv_pc% KA.fromUtf8 [9]) e al (by omega),
      saveAt c 2 24 (sp-96) 24 (rv_pc% KA.fromUtf8 [10]) e al (by omega),
      saveAt c 2 25 (sp-96) 16 (rv_pc% KA.fromUtf8 [11]) e al (by omega),
      saveAt c 2 26 (sp-96) 8 (rv_pc% KA.fromUtf8 [12]) e al (by omega),
      saveAt c 2 27 (sp-96) 0 (rv_pc% KA.fromUtf8 [13]) e al (by omega)]
  change Early.run _ (frame (pushed r sp) (spill r st (sp-96)) m) _ _ = _
  have hc : bcond .BEQ ((pushed r sp).get 12) ((pushed r sp).get 0) = decide (n = 0) := by
    change (r.get 12 == (0 : PAddr)) = _
    rw [a.size]
    by_cases eq : n = 0
    · subst n; rfl
    rw [decide_eq_false eq,beq_eq_false_iff_ne]
    intro same
    apply eq
    rw [← idx_eq small,same]; rfl
  split
  · rename_i eq
    rw [branch .BEQ 12 0 0x1c2 true resultPC (hc.trans (decide_eq_true eq))]
    rfl
  rename_i ne
  rw [branch .BEQ 12 0 0x1c2 false enterPC (hc.trans (decide_eq_false ne))]
  rfl

theorem fill (c : Context) {u : RegMap} (a : Call r sp out p n) (h : Kept (pushed r sp) u)
    (st : Bytes) (m : Memory) :
    program.run c.bank resultPC (frame u st m) 1 =
      some ((rv_pc% KA.fromUtf8 [155]),frame (u.set 13 0) (body st out p n) m) := by
  have e : (u.set 13 0).get 10 = Stack.addr out := h.out.trans a.target
  have e₁ : (u.set 13 0).get 11 = p := h.ptr.trans a.ptr
  have e₂ : (u.set 13 0).get 12 = idx n := h.len.trans a.size
  have hi := a.high
  rw [one Blocks.fromUtf8_at140]
  simp only [sites,Blocks.fromUtf8_at140,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [141]) 13 0,
      saveAt c 10 11 out 8 (rv_pc% KA.fromUtf8 [142]) e a.alignOut (by omega),
      saveAt c 10 12 out 16 (rv_pc% KA.fromUtf8 [143]) e a.alignOut (by omega),e₁,e₂]
  rfl

end M0.Runtime.Ascii
