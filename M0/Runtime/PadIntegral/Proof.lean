import M0.Runtime.PadIntegral.Enter

/-! write_prefix takes its two no-output branches. The restored
formatter dispatches through its checked vtable and forwards the slice.
Neither frame may clobber a caller byte above the original SP. -/
namespace M0.Runtime.PadIntegral
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Iris
open M0.Early.Instruction (execute)

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

variable {l : Layout} {c : Code} {s : Stack} {f : Formatter} {bank : RamBank}
    {m : Memory} {xs : Bytes} {r : RegMap}

private theorem undo (sp n : PAddr) : sp + (-n) + n = sp := by
  rw [← BitVec.sub_eq_add_neg,BitVec.sub_add_cancel]

theorem helperRun (link : Linked l c) (ok : Valid s bank) (u : RegMap) (xs : Bytes)
    (m : Memory) (sp : u.get 2 = s.outer) (ra : u.get 1 = l.entry+0xe4)
    (noSign : u.get 12 = -1) (noPrefix : u.get 13 = 0) :
    Early.run l.helper ⟨u,s.mem xs m⟩ c.helper bank =
      some (l.entry+0xe4,⟨helperResult s u,
        s.mem (Format.Spill.pushAll s.top u xs helperSaved 16) m⟩) := by
  let st := Format.Spill.pushAll s.top u xs helperSaved 16
  have innerWord (j : Nat) (hj : j < helperSaved.length) :
      read st (Format.Spill.slot s.top (16+j)) 8 = u.get helperSaved[j] :=
    Format.Spill.restore u xs helperSaved 16 j
      (Nat.le_trans (by decide : 8 * (16 + helperSaved.length) ≤ 176) ok.room) hj
  apply Instruction.link link.helper
  unfold helper
  erw [adjust s.inner (by rw [sp]; rfl),
      save (ok.inner ⟨0,by decide⟩),
      save (ok.inner ⟨1,by decide⟩),
      save (ok.inner ⟨2,by decide⟩),
      save (ok.inner ⟨3,by decide⟩),
      save (ok.inner ⟨4,by decide⟩)]
  change execute bank (l.helper+0xc) ⟨u.set 2 s.inner,s.mem st m⟩ _ = _
  erw [move (u.get 14),move (u.get 13),move (u.get 11),literal (-1),move (u.get 10),
      branch true link.skipSign (by change bcond .BEQ (u.get 12) (-1) = true; rw [noSign]; rfl),
      branch (pc := l.helper+0x2a) true link.skipText (by change bcond .BEQ (u.get 13) 0 = true; rw [noPrefix]; rfl),literal 0,
      pop (ok.inner ⟨0,by decide⟩) (innerWord 0 (by decide)),
      pop (ok.inner ⟨1,by decide⟩) (innerWord 1 (by decide)),
      pop (ok.inner ⟨2,by decide⟩) (innerWord 2 (by decide)),
      pop (ok.inner ⟨3,by decide⟩) (innerWord 3 (by decide)),
      pop (ok.inner ⟨4,by decide⟩) (innerWord 4 (by decide)),
      adjust s.outer (by exact undo s.outer 48)]
  exact jump (by change jumpPc (u.get 1) = _; rw [ra]; exact link.back)

theorem outerSaved (ok : Valid s bank) (l : Layout) (f : Formatter) (r : RegMap) (xs : Bytes)
    (j : Nat) (hj : j < saved.length) :
    read (scratch l s f r xs) (Format.Spill.slot s.top j) 8 = r.get saved[j] := by
  have := ok.room
  have index : j < 13 := hj
  have keep := Format.Spill.restore r xs saved 0 j (top := s.top)
    (by change 104 ≤ _; omega) hj
  rw [Nat.zero_add] at keep
  refine Eq.trans ?_ keep
  apply Allocation.read_ext
  intro k hk
  exact Format.Spill.outside _ _ helperSaved 16 _ (by change 168 ≤ _; omega)
    (Or.inr (by unfold Format.Spill.slot; omega))

theorem finishRun (link : Linked l c) (ok : Valid s bank) (h : Input l s f bank r xs m) :
    Early.run (l.entry+0xe4)
      ⟨helperResult s (helperArgs l s f r),s.mem (scratch l s f r xs) m⟩ c.finish bank =
      some (l.writer,⟨forwarded l s f r,s.mem (scratch l s f r xs) m⟩) := by
  have outerWord := outerSaved ok l f r xs
  apply Instruction.link link.finish
  unfold finish
  erw [branch true link.tailCall (by rfl),load h.dispatch,
      move f.receiver,move (r.get 14),move (r.get 15),
      pop (ok.outer ⟨0,by decide⟩) (outerWord 0 (by decide)),
      pop (ok.outer ⟨1,by decide⟩) (outerWord 1 (by decide)),
      pop (ok.outer ⟨2,by decide⟩) (outerWord 2 (by decide)),
      pop (ok.outer ⟨3,by decide⟩) (outerWord 3 (by decide)),
      pop (ok.outer ⟨4,by decide⟩) (outerWord 4 (by decide)),
      pop (ok.outer ⟨5,by decide⟩) (outerWord 5 (by decide)),
      pop (ok.outer ⟨6,by decide⟩) (outerWord 6 (by decide)),
      pop (ok.outer ⟨7,by decide⟩) (outerWord 7 (by decide)),
      pop (ok.outer ⟨8,by decide⟩) (outerWord 8 (by decide)),
      pop (ok.outer ⟨9,by decide⟩) (outerWord 9 (by decide)),
      pop (ok.outer ⟨10,by decide⟩) (outerWord 10 (by decide)),
      pop (ok.outer ⟨11,by decide⟩) (outerWord 11 (by decide)),
      pop (ok.outer ⟨12,by decide⟩) (outerWord 12 (by decide)),
      adjust s.sp (by exact undo s.sp 128)]
  exact jump (by exact link.dispatch)

theorem run (link : Linked l c) (ok : Valid s bank) (h : Input l s f bank r xs m) :
    Early.run l.entry ⟨r,s.mem xs m⟩ c.sites bank =
      some (l.writer,⟨forwarded l s f r,s.mem (scratch l s f r xs) m⟩) :=
  run_chain (enterRun link ok h) (run_chain (callRun link h)
    (run_chain (helperRun link ok (helperArgs l s f r) (pushed s r xs) m rfl rfl rfl rfl) (finishRun link ok h)))

theorem validWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg) (within : bank.Within machine.ram)
    {K : IProp GF} (access : Mapped.Access cpu cfg K) (link : Linked l c) (ok : Valid s bank) (h : Input l s f bank r xs m) :
    (contract (GF := GF) cpu l s f c.sites r xs m).Valid phys K cpu cfg :=
  Early.run_pathWith within cpu cfg hc access _ _ _ _ _ (run link ok h)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg) (within : bank.Within machine.ram)
    (link : Linked l c) (ok : Valid s bank) (h : Input l s f bank r xs m) :
    (contract (GF := GF) cpu l s f c.sites r xs m).Valid phys (T cpu) cpu cfg :=
  validWith cpu hc within (Mapped.Access.boot cpu hc) link ok h

end M0.Runtime.PadIntegral
