import M0.Runtime.Format.Log.Spec
import M0.Runtime.Format.Epilogue.Link

/-! Emit the final line feed and restore the exact outer invocation. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

omit [BootWindow] [CurCtx] in
private theorem finalWindows (img : Image) {sites : List Site} (h : sites ⊆ finalPath) :
    windows (GF := GF) img program.rows ⊢ windows img (Early.code sites) := by
  unfold program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  have mem := List.map_subset (fun i : Site => (i.pc,i.row)) h hs
  change s ∈ Early.code finalPath at mem
  simp only [reservedCode,List.mem_append,true_or,or_true,mem]


theorem close {d : LogFrame} {pc : PAddr} {q : RegMap} {sites : List Site}
    (session : Session cpu c K vec F img)
    (h : Outer d r xs q ys) (ra : r.get 1 = loggedPC) (data : LineBytes img)
    (ro : ReadOnly img (Node.Cpus.memory ys m))
    (path : Early.run pc (frame u ys m) sites Allocation.imageBank =
      some (writerPC,frame (newlineCall q) ys m))
    (checked : codeOK img (Early.code sites) = true)
    (view : windows (GF := GF) img program.rows ⊢ windows img (Early.code sites)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu pc ∗ K ∗ (frame u ys m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ z, ⌜Done d r xs (closeRegs d r q z) ys⌝ -∗
        Binary.resumeAt K cpu c loggedPC
          iprop((frame (closeRegs d r q z) ys m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  obtain ⟨access,svc,direct,cfg,ready,same,code⟩ := session
  unfold Binary.resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  have ok := code.finalOK
  rw [finalPath,Early.code,List.map_append,codeOK_append,Bool.and_eq_true] at ok
  have enter := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    path img checked
  have loop := WriteStr.nonemptyWith (r := newlineCall q) (img := img)
    (m := Node.Cpus.memory ys m) (bank := Allocation.imageBank)
    (p := formatString+7) (n := 1) (dest := literalPC) (stop := formatString+8)
    access svc direct imageWithin code.checked.1 cfg ready
    (newlineArgs q data ro) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (newlineCall q).get 1 = literalPC by kernel_rfl]
      kernel_rfl)
  have stack (s : RegMap) : Early.State.mk s (Node.Cpus.memory ys m) = frame s ys m := rfl
  simp only [stack,← writerCode.eq_def,← lineSent.eq_def] at loop
  icases view $$ Hw with Hbefore
  icases Input.writerWindows (GF := GF) img $$ Hw with Hloop
  icases finalWindows (GF := GF) img (sites := afterNewline)
    (List.subset_append_right ..) $$ Hw with Hafter
  unfold Binary.resumeAt at enter loop
  iapply enter
  iframe Hbefore Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  rw [same] at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  obtain ⟨run,ret,gp,t,u₂,stackOk⟩ := finishAt h ra v data ro
  have finish := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _ run img ok.2
  unfold Binary.resumeAt at finish
  iapply finish
  iframe Hafter Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hlogged
  have result : Done d r xs (closeRegs d r q v) ys := ⟨ret,gp,t,u₂,stackOk⟩
  iapply HΦ $$ %v %result Hc Hclk Hp HT
  iframe Hlogged Htrap HF

theorem finish (session : Session cpu c K vec F img)
    (h : RangeResultAt d base limit r (childBytes r w xs d) u ys)
    (ra : r.get 1 = loggedPC) (data : EndBytes img d) (ro : ReadOnly img (Node.Cpus.memory ys m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu (rv_pc% KA.fmtWrite [124]) ∗ K ∗ (frame u ys m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ z, ⌜Done d r xs (finalRegs r w xs u z d) ys⌝ -∗
        Binary.resumeAt K cpu c loggedPC
          iprop((frame (finalRegs r w xs u z d) ys m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have ok := session.code.finalOK
  rw [finalPath,Early.code,List.map_append,codeOK_append,Bool.and_eq_true] at ok
  exact close session (rangeOuter h) ra data.line ro (newline h data ro) ok.1
    (finalWindows (sites := toNewline) img (List.subset_append_left ..))

end M0.Runtime.Format.Console.Log
