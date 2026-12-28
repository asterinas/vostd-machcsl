import M0.Runtime.Format.Epilogue.Link

/-! Finish the nested formatting call, issue the final line feed and
return to the logger. The writer may receive any SBI return value. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def loggedPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := Console.loggedPC
  state f real rest := iprop%
    ∃ r xs m w u ys v, ⌜program.run i.config.ram KA.nodeFind (i.tailStart k img f) n =
      some (KA.fmtWrite,frame r xs m) ∧ Report i.config (frame r xs m) ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      ReadOnly img (Node.Cpus.memory ys m) ∧
      Console.Returned r (Console.finalRegs r w xs u v) FrameMeta.logSP ∧
      (Console.finalRegs r w xs u v).get 3 = r.get 3 ∧
      ∀ j, 0x3d80 ≤ j → ys j = xs j⌝ ∗
      (frame (Console.finalRegs r w xs u v) ys m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [Reset.StubWindow] [CurCtx] in
private theorem finalWindows (img : Image) {sites : List Site} (h : sites ⊆ Console.finalPath) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code sites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  have mem := List.map_subset (fun i : Site => (i.pc,i.row)) h hs
  change s ∈ Early.code Console.finalPath at mem
  simp only [Console.reservedCode,List.mem_append,true_or,or_true,mem]

theorem toLogged (code : Console.Linked img) (data : Console.EndBytes img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) ⊢
    resumeAt cpu c (KA.fmtWrite+0x15a) ((i.rangePoint k img n).state f real rest) := by
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have before : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have base : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have cfg := Sbi.post_config base before requestPC
  have ready := before.postReady requestPC
  have svc : Sbi.Service cpu (f .mtvec) (Sbi.fallbackAt (GF := GF) Reset.vector) :=
    Sbi.fallback_service_at cpu Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)
  dsimp only [loggedPoint,rangePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %facts, Hs, Hpool, #Hw, Hbase, Hchosen,
    Hfind, Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,report,h,ro⟩ := facts
  have ok := code.finalOK
  rw [Console.finalPath,Early.code,List.map_append,codeOK_append,Bool.and_eq_true] at ok
  have enter := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.newline h data ro) img ok.1
  let q := Console.toLiteral r w xs u
  have loop := WriteStr.nonempty (r := Console.newlineCall q) (img := img)
    (m := Node.Cpus.memory ys m) (bank := Allocation.imageBank)
    (p := formatString+7) (n := 1) (dest := Console.literalPC) (stop := formatString+8)
    svc (show BitVec.extractLsb' 0 2 (f .mtvec) = 0#2 by
      change BitVec.extractLsb' 0 2 Reset.vector = 0#2
      decide +kernel) Console.imageWithin code.checked.1 cfg ready
    (Console.newlineArgs q data ro) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (Console.newlineCall q).get 1 = Console.literalPC by kernel_rfl]
      kernel_rfl)
  have stack (s : RegMap) : Early.State.mk s (Node.Cpus.memory ys m) = frame s ys m := rfl
  simp only [stack,← Console.writerCode.eq_def,← Console.lineSent.eq_def,q] at loop
  icases finalWindows (GF := GF) img (sites := Console.toNewline)
    (List.subset_append_left ..) $$ Hw with Hbefore
  icases writerWindows (GF := GF) img $$ Hw with Hloop
  icases finalWindows (GF := GF) img (sites := Console.afterNewline)
    (List.subset_append_right ..) $$ Hw with Hafter
  unfold resumeAt at enter loop
  iapply enter
  iframe Hbefore Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  rw [show Sbi.post (Sbi.post (afterService f) requestPC) requestPC =
      Sbi.post (afterService f) requestPC by rfl] at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  obtain ⟨run,info⟩ := Console.finishLog h report.arguments v data ro
  have finish := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _ run img ok.2
  unfold resumeAt at finish
  iapply finish
  iframe Hafter Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hlogged
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys, v
  isplit
  · ipureintro
    exact ⟨initial,report,h,ro,info⟩
  iframe Hlogged Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

theorem resumeLogged (code : Console.Linked img) (data : Console.EndBytes img)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.rangePoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ start := by
  have cont := i.toLogged k (n := n) code data real (unusedRegs (GF := GF) (i.hart k) start)
  unfold logPrefix at prev ⊢
  dsimp only [loggedPoint,rangePoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def loggedSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ (i.handoffFile k)

def loggedReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.loggedPoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

theorem supervisorLogged (code : Console.Linked img) (data : Console.EndBytes img)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.rangeSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.loggedSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeLogged k code data (finish f σ facts)⟩

theorem bootLogged (code : Console.Linked img) (data : Console.EndBytes img) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.rangeReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.loggedReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeLogged k code data (finish f g).2⟩⟩

end M0.Runtime.Input
