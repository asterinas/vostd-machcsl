import M0.Runtime.PadIntegral.Return
import M0.Runtime.Format.Return

/-! Compose the two stack frames, the indirect writer, each firmware
call, and the return from LowerHex. The writer's SBI result is arbitrary. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private theorem codeAppend {img : Image} {a b : List Site} :
    codeOK img (Early.code (a ++ b)) = true ↔
      codeOK img (Early.code a) = true ∧ codeOK img (Early.code b) = true := by
  rw [show Early.code (a ++ b) = Early.code a ++ Early.code b by simp [Early.code],
    codeOK_append,Bool.and_eq_true]

theorem Linked.integralParts [Board] {img : Image} (code : Linked img) :
    codeOK img (Early.code integralCode.sites) = true ∧
    codeOK img (Early.code hexExit) = true ∧
    codeOK img (Early.code toDots) = true ∧
    codeOK img (Early.code toRangeEnd) = true := by
  simpa only [integralPath,codeAppend] using code.integralOK

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem integralWindows (img : Image) (sites : List Site)
    (sub : sites ⊆ integralPath) :
    windows (GF := GF) img program.rows ⊢ windows img (Early.code sites) := by
  unfold program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  have mem : s ∈ Early.code integralPath := List.map_subset (fun i : Site => (i.pc,i.row)) sub hs
  simp only [reservedCode,List.mem_append,mem,true_or,or_true]

namespace Endpoint
variable [BootWindow] [CurCtx] {e : Endpoint} {q r : RegMap} {ds : List LowerHex.Byte}
    {x : PAddr} {m : Memory} {img : Image} {st live : Bytes} {cpu : CPU} {c : MConf}
    {vec : PAddr} {F : IProp GF}

omit [Board] [BootWindow] [CurCtx] in
private theorem rows (out : LowerHex.Output hexLayout e.buffer r x q ds) :
    WriteStr.writerLayout.rows ds.reverse = writerCode := by
  have := out.nonempty
  cases h : ds.reverse with
  | cons => rfl
  | nil => simp at h; simp [h] at this

theorem emitWith {K : IProp GF} (access : ∀ cfg, Config (GF := GF) cfg → Mapped.Access cpu cfg K)
    (svc : Sbi.Service cpu vec F) (direct : BitVec.extractLsb' 0 2 vec = 0#2)
    (cfg : Config (GF := GF) c) (ready : Sbi.Ready c)
    (code : Linked img) (ro : ReadOnly img (Node.Cpus.memory live m))
    (valid : e.Valid) (start : e.Ready r st) (out : LowerHex.Output hexLayout e.buffer r x q ds) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu hexLayout.pad ∗ K ∗ (frame q (e.digits st ds) m).own cpu ∗
      Sbi.trap cpu vec ∗ F ∗
      (∀ v, Binary.resumeAt K cpu (Sbi.post c requestPC) e.ret
        iprop((frame (e.returned q ds v) (e.output q st ds) m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢
      wpLoop cpu := by
  have route : Binary.path phys K cpu c hexLayout.pad ((frame q (e.digits st ds) m).own cpu)
      (Early.code integralCode.sites) writerPC
      ((frame (e.forward q) (e.output q st ds) m).own cpu : IProp GF) :=
    PadIntegral.validWith (s := e.stack) (c := integralCode) (l := integralLayout) (f := serial)
      (r := q) (xs := e.digits st ds) (m := m) cpu cfg imageWithin (access _ cfg) integralLinked valid.slots (input valid start out ro code.data)
  have enter := route img code.integralParts.1
  have writer := WriteStr.writeStrWith (xs := ds.reverse) (img := img) (r := e.forward q)
    (m := Node.Cpus.memory (e.output q st ds) m) access svc direct imageWithin
    (by rw [rows out]; exact code.checked.1) cfg ready
    (PadIntegral.writer valid.slots valid.buf out integralLayout serial (e.saved st))
  unfold WriteStr.Contract at writer
  rw [rows out,after out,target out,show WriteStr.writerLayout.entry = writerPC by rfl] at writer
  have stack (u : RegMap) :
      Early.State.mk u (Node.Cpus.memory (e.output q st ds) m) = frame u (e.output q st ds) m := rfl
  simp only [stack,← sent.eq_def] at writer
  have postCfg := Sbi.post_config cfg ready requestPC
  unfold Binary.resumeAt at enter
  unfold Binary.resumeAt at writer
  unfold Binary.resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hq,Htrap,HF,HΦ⟩
  icases integralWindows (GF := GF) img integralCode.sites
    (fun _ h => List.mem_append_left _ h) $$ Hw with Henter
  icases Input.writerWindows (GF := GF) img $$ Hw with Hwriter
  icases integralWindows (GF := GF) img hexExit
    (fun _ h => List.mem_append_right _ (List.mem_append_left _ h)) $$ Hw with Hexit
  iapply enter
  iframe Henter Hc Hclk Hp HT Hq
  iintro Hc Hclk Hp HT Hregs
  iapply writer
  iframe Hwriter Hc Hclk Hp HT Hregs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have leave := run_pathWith imageWithin cpu _ postCfg (access _ postCfg) _ _ _ _ _
    (exit (m := m) valid st q out.bounds v) img code.integralParts.2.1
  unfold Binary.resumeAt at leave
  iapply leave
  iframe Hexit Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hu
  iapply HΦ $$ %v Hc Hclk Hp HT
  iframe Hu Htrap HF

theorem emit (svc : Sbi.Service cpu vec F) (direct : BitVec.extractLsb' 0 2 vec = 0#2)
    (cfg : Config (GF := GF) c) (ready : Sbi.Ready c)
    (code : Linked img) (ro : ReadOnly img (Node.Cpus.memory live m))
    (valid : e.Valid) (start : e.Ready r st) (out : LowerHex.Output hexLayout e.buffer r x q ds) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu hexLayout.pad ∗ T cpu ∗ (frame q (e.digits st ds) m).own cpu ∗
      Sbi.trap cpu vec ∗ F ∗
      (∀ v, resumeAt cpu (Sbi.post c requestPC) e.ret
        iprop((frame (e.returned q ds v) (e.output q st ds) m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢
      wpLoop cpu :=
  emitWith (fun _ c => Access.boot cpu c) svc direct cfg ready code ro valid start out

end Endpoint
end M0.Runtime.Format.Console
