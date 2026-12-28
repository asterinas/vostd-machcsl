import M0.Runtime.PadIntegral.Steps

/-! The positive, unsigned display selects no sign and no alternate
prefix. A zero width never takes the padding branch, for any slice length. -/
namespace M0.Runtime.PadIntegral
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open M0.Early.Instruction (execute)

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {l : Layout} {c : Code} {s : Stack} {f : Formatter} {bank : RamBank}
    {m : Memory} {xs : Bytes} {r : RegMap}

private theorem addLength (v : PAddr) (he : r.get 8 = v := by rfl)
    (z : r.get 10 = 0#64 := by rfl) {pc npc : PAddr} {ops : List Instruction} :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.add 24 8 10))⟩::ops) =
      execute bank npc ⟨r.set 24 v,m⟩ ops := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,
    applyWord_eq,he,z,BitVec.add_zero,ite_eq_left (by decide : (24 : Reg) ≠ 0),Option.map_some,Option.bind_some]

theorem enterRun (link : Linked l c) (ok : Valid s bank) (h : Input l s f bank r xs m) :
    Early.run l.entry ⟨r,s.mem xs m⟩ c.enter bank =
      some (l.entry+0xc0,⟨checked s r,s.mem (pushed s r xs) m⟩) := by
  apply Instruction.link link.enter
  unfold enter
  erw [adjust s.outer (by rw [h.sp]; rfl),
      save (ok.outer ⟨0,by decide⟩),
      save (ok.outer ⟨1,by decide⟩),
      save (ok.outer ⟨2,by decide⟩),
      save (ok.outer ⟨3,by decide⟩),
      save (ok.outer ⟨4,by decide⟩),
      save (ok.outer ⟨5,by decide⟩),
      save (ok.outer ⟨6,by decide⟩),
      save (ok.outer ⟨7,by decide⟩),
      save (ok.outer ⟨8,by decide⟩),
      save (ok.outer ⟨9,by decide⟩),
      save (ok.outer ⟨10,by decide⟩),
      save (ok.outer ⟨11,by decide⟩),
      save (ok.outer ⟨12,by decide⟩)]
  change execute bank (l.entry+0x1c) ⟨r.set 2 s.outer,s.mem (pushed s r xs) m⟩ _ = _
  erw [move (r.get 15),move (r.get 14),move (r.get 13),move (r.get 12),move (r.get 10),
      branch false link.sign (by change bcond .BEQ (r.get 11) 0 = false; rw [h.positive]; rfl),
      load h.flags,core 10 (0x62000020#64 <<< 42),core 10 0,core 11 (-1),core 21 (-1),
      addLength (r.get 15),core 10 (0x62000020#64 <<< 40)]
  rw [branch true link.fast (by kernel_rfl)]
  rfl

theorem callRun (link : Linked l c) (h : Input l s f bank r xs m) :
    Early.run (l.entry+0xc0) ⟨checked s r,s.mem (pushed s r xs) m⟩ c.call bank =
      some (l.helper,⟨helperArgs l s f r,s.mem (pushed s r xs) m⟩) := by
  apply Instruction.link link.call
  unfold call
  erw [literal 0,load h.width,
      branch false link.pad (by
        change decide ((r.get 15).toNat < 0) = false
        simp),
      load h.writer (by exact BitVec.add_zero _),load h.table,
      move f.receiver,move f.table,move (-1),move 0,move (r.get 13),
      core 1 (l.callee.upper (l.entry+0xdc)),execute,ite_eq_left rfl]
  change some (withWord (l.callee.upper (l.entry+0xdc)) (fun a =>
    jumpPc (a + BitVec.signExtend 64 l.callee.lo)),
    Early.State.mk (helperArgs l s f r) (s.mem (pushed s r xs) m)) = _
  rw [withWord_eq,← LowerHex.Ref.addr,link.callee]

end M0.Runtime.PadIntegral
