import M0.Runtime.Format.Inline.Proof
import M0.Runtime.Format.Log.Spec

/-! Compose the linked formatter prologue, inline branch and nonempty
writer loop. The original translation resource and trap return to the
outer formatter together with the restored frame. -/
namespace M0.Runtime.Format.Console.Inline
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6500000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r : RegMap} {xs : Bytes} {m : Memory}

omit [BootWindow] [CurCtx] in
private theorem pathWindows (img : Image) (included : rows ⊆ program.rows) :
    windows (GF := GF) img program.rows ⊢ windows img (Format.entry.rows ++ rows) := by
  apply Replay.Program.subsetWindows
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · unfold program
    rw [Replay.Program.rows_reserve]
    have atEntry : toWriter.lookup Format.entry.pc = some Format.entry := by kernel_rfl
    exact List.mem_append_left _ ((Replay.Program.selected atEntry).2 _ h)
  exact included h

theorem run (session : Log.Session cpu c K vec F img) (ok : codeOK img rows = true)
    (included : rows ⊆ program.rows) (data : Text img) (args : Args r)
    (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu KA.fmtWrite ∗ K ∗ (frame r xs m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ v, ⌜Done r xs (result r v) (stack r xs)⌝ -∗
        Binary.resumeAt K cpu c returnPC
          iprop((frame (result r v) (stack r xs) m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  obtain ⟨access,svc,direct,cfg,ready,same,code⟩ := session
  have prologue := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (Layer.run (st := xs) (rest := m) .kspace .inner args.sp args.out args.table args.len)
  have loadPath := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (dispatch args.ptr code.data (ro.newStack (stack r xs)))
  have reach := prologue.append loadPath img (by
    rw [Binary.codeOK_append,Bool.and_eq_true]; exact ⟨code.first.instructions,ok⟩)
  have loop := WriteStr.nonemptyWith (r := call r) (img := img)
    (m := Node.Cpus.memory (stack r xs) m) (bank := Allocation.imageBank)
    (p := textAt) (n := byteCount) (dest := returnPC) (stop := textAt+byteCount)
    access svc direct imageWithin code.checked.1 cfg ready
    (writerArgs r data (ro.newStack (stack r xs))) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (call r).get 1 = r.get 1 by kernel_rfl,args.ra]
      kernel_rfl)
  have mem (s : RegMap) : Early.State.mk s (Node.Cpus.memory (stack r xs) m) =
      frame s (stack r xs) m := rfl
  simp only [mem,← writerCode.eq_def,← result.eq_def,same] at loop
  unfold Binary.resumeAt at reach loop ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  icases pathWindows (GF := GF) img included $$ Hw with Hpath
  icases Input.writerWindows (GF := GF) img $$ Hw with Hloop
  change windows (GF := GF) img (Format.entry.rows ++ rows) ∗ _ ⊢ _ at reach
  iapply reach
  iframe Hpath Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %v
  iapply HΦ $$ %v %(returned r xs v)

end M0.Runtime.Format.Console.Inline
