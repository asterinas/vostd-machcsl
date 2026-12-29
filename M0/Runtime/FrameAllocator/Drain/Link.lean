import M0.Runtime.FrameAllocator.Drain.Trace
import M0.Runtime.FrameAllocator.Drain.Step
import M0.Runtime.FrameAllocator.Account.Link

/-! Iterate the linked allocator call sites over the complete schedule.
The recursive call consumes one job. Both loops reuse their original
code windows and run under the live descriptor translation token. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open Format Iris Iris.BI Iris.ProofMode
variable {b : BootConfig} {img : Image} {r : RegMap} {c : Cursors} {pool : FreeRAM}
    {s t u v q a : State} {m : Memory} {fresh : Bool} {model : Model} {x y : Job} {xs ys : List Job}

theorem writeRows : code Feed.Log.sites ++ WriteLog.rows ⊆ Format.Console.program.rows := by
  rw [Format.Console.program,Replay.Program.rows_reserve]
  intro x hx
  simp only [Format.Console.reservedCode,Format.Console.inventoryCode,FirstLog.rows,List.mem_append] at hx ⊢
  grind only

theorem insertionRows : Step.rows ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro x hx
  simp only [Step.rows,Sequence.rows,Sequence.body,Chunk.revisit,Chunk.invokeRows,
    FrameAllocator.Choose.rows,Advance.rows,Advance.sites,Advance.body,Sweep.sites,
    Console.reservedCode,Console.allocatorCode,Console.inventoryCode,Console.insertionCode,
    FirstLog.rows,Begin.rows,Start.rows,Start.sites,Submit.rows,Advance.extraRows,FrameAllocator.Resume.extraRows,
    Return.rows,Early.code,List.map_append,List.mem_append] at hx ⊢
  grind only

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {cfg : MConf} {vec : PAddr} {F : IProp GF} {rsw : Nat → BitVec 2}

theorem valid (session : Console.Log.Session cpu cfg (Tree.token cpu b rsw) vec F img)
    (code : Account.ImageOK img) (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c pool) (ready : Ready b img c r x xs model s)
    (suffix : (x::xs) <:+ schedule b c) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu Insert.entry ∗ Tree.token cpu b rsw ∗ s.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt (Tree.token cpu b rsw) cpu cfg Take.returnPC
        iprop(∃ t : State, ⌜Trace b img c r x xs model s t⌝ ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  induction xs generalizing x model s
  all_goals
    have run := Step.valid (rsw := rsw) cpu session.cfg Console.imageWithin p cov ram code.buddy
      ready.step suffix img (Early.codeOK_subset img session.code.programCode.instructions insertionRows)
    simp only [List.head?_nil,List.head?_cons,Advance.dest,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,ite_true,ite_false] at run
    unfold Binary.resumeAt at run ⊢
    iintro ⟨#Hw,Hc,Hclk,Hp,HK,Hs,Htrap,HF,HΦ⟩
    icases Replay.Program.subsetWindows (GF := GF) img insertionRows $$ Hw with Hstep
    iapply run
    iframe Hstep Hc Hclk Hp HK Hs
    iintro Hc Hclk Hp HK ⟨%u,%step,Hu⟩
  next =>
    iapply HΦ $$ Hc Hclk Hp HK
    iexists u
    iframe Hu Htrap HF
    ipureintro
    exact .last step
  next =>
    rename_i y ys ih
    have mem := suffix.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have globals := ready.globals step
    obtain ⟨v,record,enter⟩ := WriteLog.enter cpu session.cfg Console.imageWithin
      (session.access cfg session.cfg) globals (ready.args step (y := y) rfl)
    have logCall := enter img (Early.codeOK_subset img session.code.programCode.instructions writeRows)
    unfold Binary.resumeAt at logCall
    icases Replay.Program.subsetWindows (GF := GF) img writeRows $$ Hw with Hlog
    iapply logCall
    iframe Hlog Hc Hclk Hp HK Hu
    iintro Hc Hclk Hp HK ⟨%w,%log,Hw'⟩
    have stack := (ready.serviceAfter step).stack.keep (record.shape.trans log.footprint.toShape)
    have more := Account.valid session code step.gp globals
      (BitVec.le_of_lt (Advance.bounded p supply mem).nonempty) record log stack (Advance.range p supply cov mem)
    unfold Binary.resumeAt at more
    iapply more
    iframe Hw Hc Hclk Hp HK Hw' Htrap HF
    iintro Hc Hclk Hp HK ⟨%a,%charged,Ha,Htrap,HF⟩
    have tail := ih (again p supply suffix ready step charged) ((List.suffix_cons ..).trans suffix)
    unfold Binary.resumeAt at tail
    iapply tail
    iframe Hw Hc Hclk Hp HK Ha Htrap HF
    iintro Hc Hclk Hp HK ⟨%t,%trace,Ht,Htrap,HF⟩
    iapply HΦ $$ Hc Hclk Hp HK
    iexists t
    iframe Ht Htrap HF
    ipureintro
    exact .more step charged trace

end M0.Runtime.FrameAllocator.Drain
