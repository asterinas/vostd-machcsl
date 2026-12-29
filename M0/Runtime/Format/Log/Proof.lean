import M0.Runtime.Format.Log.Separator
import M0.Runtime.Format.Log.Body
import M0.Runtime.Format.Log.Finish
import M0.Runtime.Format.WriteRange

/-! Compose both writer calls, the nested formatter, the hexadecimal
endpoints and the two returns. Neither the message nor the stack is
supplied by the interpreter. All reads are proved on the caller state. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

omit [BootWindow] [CurCtx] in
private theorem initialWindows (img : Image) :
    windows (GF := GF) img program.rows ⊢ windows img (Format.entry.rows ++ route.rows) := by
  unfold program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro i hi
  apply List.mem_append_left
  have part (p : Replay.Piece) (found : toWriter.lookup p.pc = some p) :
      p.rows ⊆ toWriter.rows := fun _ h => (Replay.Program.selected found).2 _ h
  rcases List.mem_append.mp hi with h|h
  · exact part Format.entry (by kernel_rfl) h
  exact part route (by kernel_rfl) h

theorem enter {d : LogFrame} (h : Session cpu c K vec F img) (a : Header d r xs m)
    (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      (frame r xs m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ v, Binary.resumeAt K cpu c returnPC
        iprop((frame (sent (request r d) (infoText+4) v) (buffer r xs d) m).own cpu ∗ Sbi.trap cpu vec ∗ F))
      ⊢ wpLoop cpu := by
  obtain ⟨access,svc,direct,cfg,ready,same,code⟩ := h
  have prologue := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (runEntry (st := xs) (rest := m) d a.sp a.out a.table a.array)
  have requestPath := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (toRequest d code.data a.args.toLevelArgs a.fmt (ro.newStack _))
  have reach := prologue.append requestPath img (by
    rw [Binary.codeOK_append,Bool.and_eq_true]; exact ⟨code.first.instructions,code.more.instructions⟩)
  have loop := writeSliceWith access svc direct imageWithin code.loopOK cfg ready
    (requestLive r d) (message code.info (ro.newStack (buffer r xs d)))
  rw [same] at loop
  unfold Binary.resumeAt at reach loop ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  icases initialWindows (GF := GF) img $$ Hw with Hstart
  icases Input.loopWindows (GF := GF) img $$ Hw with Hloop
  change windows (GF := GF) img (Format.entry.rows ++ route.rows) ∗ _ ⊢ _ at reach
  iapply reach
  iframe Hstart Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF HΦ

theorem toChild {d : LogFrame} (h : Session cpu c K vec F img) (a : Header d r xs m)
    (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      (frame r xs m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ w, Binary.resumeAt K cpu c KA.fmtWrite
        iprop((frame (childRegs r w xs d) (childStack r w xs d) m).own cpu ∗ Sbi.trap cpu vec ∗ F))
      ⊢ wpLoop cpu := by
  have first := enter h a ro
  unfold Binary.resumeAt at first ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  iapply first
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Ha,Htrap,HF⟩
  have sepPath := separator (r := r) h v a.args (ro.newStack _)
  unfold Binary.resumeAt at sepPath
  iapply sepPath
  iframe Hw Hc Hclk Hp HT Ha Htrap HF HΦ

theorem valid (h : Session cpu c K vec F img) (a : Args d base limit r xs m)
    (text : Literals img d) (dots : Dots img) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      (frame r xs m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ t ys, ⌜Done d r xs t ys⌝ ∗ (frame t ys m).own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have first := toChild h a.toHeader ro
  unfold Binary.resumeAt at first ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  iapply first
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %w Hc Hclk Hp HT ⟨Hb,Htrap,HF⟩
  have inner := body (r := r) (w := w) h text.body text.flags a.pair a.range a.start (ro.newStack _)
  unfold Binary.resumeAt at inner
  iapply inner
  iframe Hw Hc Hclk Hp HT Hb Htrap HF
  iintro %x %q %ds %lower Hc Hclk Hp HT ⟨Hu,Htrap,HF⟩
  have digits :=  writeRange h.access h.service h.direct h.cfg h.ready h.same h.code dots
    (show First d base r w x xs q ds from lower) a.stop (ro.newStack _)
  unfold Binary.resumeAt at digits
  iapply digits
  iframe Hw Hc Hclk Hp HT Hu Htrap HF
  iintro Hc Hclk Hp HT ⟨%u,%ys,%range,Hout,Htrap,HF⟩
  have close := finish h range a.ra text.ending (ro.newStack ys)
  unfold Binary.resumeAt at close
  iapply close
  iframe Hw Hc Hclk Hp HT Hout Htrap HF
  iintro %z %post Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists finalRegs r w xs u z d, ys
  iframe Ht
  ipureintro
  exact post

end M0.Runtime.Format.Console.Log
