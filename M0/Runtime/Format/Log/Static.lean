import M0.Runtime.Format.Log.Link
import M0.Runtime.Format.Inline.Link

/-! Specialize the nested formatter to the page-table announcement.
Its static string and odd length come from the caller's stack record. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped FrameAllocator
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4700000

variable {r q : RegMap} {xs ys : Bytes} {m : Memory} {w : PAddr}

structure Static (r : RegMap) (xs : Bytes) (m : Memory) : Prop extends Header .kspace r xs m where
  ptr : read xs (payloadOff .kspace) 8 = Inline.textAt
  len : read xs (payloadOff .kspace+8) 8 = Kspace.Record.len

theorem staticArgs {head : Span} {s : State}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (log : WriteLog.Post s ⟨r,head :: stackArea xs :: m⟩ Inline.textAt Kspace.Record.len .kspace) :
    Static r xs (head :: m) := by
  have f : WriteLog.Place.Static (head :: stackArea xs :: m) Inline.textAt Kspace.Record.len := log.fields
  refine ⟨header hi log,?_,?_⟩
  · exact (Allocation.head_word (s := stackArea xs)
      (a := physical (WriteLog.Place.kspace.record+16)) (n := 8)
      (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp
        ((FrameAllocator.stackWord hi).mp f.format)
  · rw [show payloadOff .kspace + 8 =
        (physical (WriteLog.Place.kspace.record+24)).toNat - initStackPA.toNat by decide +kernel]
    exact (Allocation.head_word (s := stackArea xs)
      (a := physical (WriteLog.Place.kspace.record+24)) (n := 8)
      (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp
        ((FrameAllocator.stackWord hi).mp f.args)

theorem staticOuter (h : Inline.Done (childRegs r w xs .kspace) (childStack r w xs .kspace) q ys) :
    Outer .kspace r xs q ys := by
  refine ⟨savedOuter (w := w) (xs := xs) ?_,h.stack,h.gp,h.s10,h.s11,?_⟩
  · exact fun j hj => h.above j (Nat.le_trans (by decide +kernel) hj)
  intro j hj
  exact (h.above j (Nat.le_trans (Nat.sub_le ..) hj)).trans
    ((above .kspace _ j hj).trans (stored_above .kspace _ _ _ _ hj))

theorem inlineRows : Inline.rows ⊆ program.rows := by
  rw [program,Replay.Program.rows_reserve]
  intro x hx
  simp only [reservedCode,kspaceCode,List.mem_append,hx,or_true,true_or]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}

theorem staticCall (h : Session cpu c K vec F img) (a : Static r xs m)
    (text : Inline.Text img) (line : LineBytes img) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      (frame r xs m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ t ys, ⌜Done .kspace r xs t ys⌝ ∗ (frame t ys m).own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have first := toChild h a.toHeader ro
  unfold Binary.resumeAt at first ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  iapply first
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %w Hc Hclk Hp HT ⟨Hb,Htrap,HF⟩
  obtain ⟨sp,ra,out,table,ptr,len⟩ := childArgs .kspace r w xs
  have args : Inline.Args (childRegs r w xs .kspace) :=
    ⟨ra,sp,out,table,ptr.trans a.ptr,len.trans a.len⟩
  have ok := Early.codeOK_subset img h.code.programCode.instructions inlineRows
  have inner := Inline.run h ok inlineRows text args (ro.newStack (childStack r w xs .kspace))
  unfold Binary.resumeAt at inner
  iapply inner
  iframe Hw Hc Hclk Hp HT Hb Htrap HF
  iintro %v %done Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have tail := close h (staticOuter done) a.ra line (ro.newStack _)
    (literalRun done.toReturned line (ro.newStack _)) h.code.checked.2.1 (Input.literalWindows img)
  unfold Binary.resumeAt at tail
  iapply tail
  iframe Hw Hc Hclk Hp HT Hout Htrap HF
  iintro %z %post Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists closeRegs .kspace r (Inline.result (childRegs r w xs .kspace) v) z,
    Inline.stack (childRegs r w xs .kspace) (childStack r w xs .kspace)
  iframe Ht
  ipureintro
  exact post

theorem kspace {s t : State} (h : Session cpu c K vec F img)
    (log : WriteLog.Post s t Inline.textAt Kspace.Record.len .kspace) (stack : Framed t.mem)
    (text : Inline.Text img) (line : LineBytes img) (ro : ReadOnly img t.mem) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ u : State, ⌜Back t u .kspace⌝ ∗ u.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  refine framed (cpu := cpu) (c := c) (K := K) (vec := vec) (F := F) log stack ro ?_
  intro r head xs m hi logged mem
  dsimp only [location]
  exact staticCall h (staticArgs (r := r) (head := head) (xs := xs) (m := m) hi logged) text line mem

end M0.Runtime.Format.Console.Log
