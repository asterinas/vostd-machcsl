import M0.Runtime.Metadata.Mark.Call.Prepare
import M0.Runtime.Metadata.Construct.Link

/-! Return to the reverse scan after checking the segment constructor's
actual output byte. -/
namespace M0.Runtime.Metadata.Mark.Call
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)

set_option maxHeartbeats 1300000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n i : Nat}
    {r : FreeRAM} {s t : State} {j : Job} {x : Region}

open Iris

private def testOps (j : Job) : List Instruction :=
  let p := ret j
  [⟨p,p+4,.load .lbu 10 2 88⟩,
   ⟨p+4,p+(match j with | .dtb => 8 | _ => 6),.core (.simple
     (.branch .BEQ 10 0 ((Select.nextPC - (p+4)).truncate 13)))⟩]

theorem success (j : Job) (sp : t.regs.get 2 = metaSP)
    (ok : PadIntegral.Read imageBank t.mem (metaSP+88) 1 0) :
    Early.run (ret j) t (test j) imageBank =
      some (Select.nextPC,⟨t.regs.set 10 0,t.mem⟩) := by
  apply Instruction.link (ops := testOps j) (by cases j <;> kernel_rfl)
  unfold testOps
  erw [PadIntegral.load (op := .lbu) (x := 0) ok (by exact congrArg (·+88) sp),
       PadIntegral.branch (dest := Select.nextPC) true (by decide +kernel) (by rfl)
         (by cases j <;> kernel_rfl)]
  rfl

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : Ready b c done j i x s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (pc j)
      (s.own cpu) (rows j) Select.nextPC (t.own cpu) ∧ Post b c done j i s t := by
  have access := Tree.access cpu hc b rsw
  have first := Route.path cpu hc bank access (prepare h)
  have ready := Stock.ready (s := called j b x s) (ra := ret j)
    h.stock p supply pages h.new h.active h.sp rfl (congrArg Scan.Interval.lo h.span)
    (h.hi.trans (congrArg Scan.Interval.hi h.span)) rfl (by cases j <;> decide +kernel)
  obtain ⟨t,run,post⟩ := Construct.pathAt (rsw := rsw) j.kind.segment cpu hc bank p cov ram ready
  have sp := (post.regs 2).trans h.sp
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (success j sp post.ok)
  refine ⟨_,(first.append run).append last,?_,Stock.step (t := t) (s := called j b x s) h.stock p supply
    pages h.new post,sp,post.regs 3,(post.regs 9).trans h.info,post.shape,?_⟩
  · exact ⟨(post.regs 8).trans h.base,(post.regs 18).trans h.jumps,(post.regs 19).trans h.limit,
      (post.regs 20).trans h.mask,(post.regs 21).trans h.endp⟩
  exact fun w a b c d => post.keep p w a b c d

end M0.Runtime.Metadata.Mark.Call
