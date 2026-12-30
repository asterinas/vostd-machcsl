import Verification.M0.Regression.RelocatedSuffix
import M0.Certificates.Rejected

/-! The root NOP in the extended tree precedes /soc and /chosen. The
resource decoder succeeds. The linked reader takes the missing /chosen
branch with a zero result in a0. The initrd check starts at its own
entry, independently of the argument query. Both branches reach the
linked core::option calls. The handlers themselves are outside the proof. -/
namespace M0.RejectedRootNop
open Lean MachCSL LeanRV64D M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)
open M0.RelocatedSuffix (long)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def argsStop := rv_pc% KA.chosen [47]
def initrdStop := rv_pc% KA.initramfs [92]
def missing (stop : PAddr) (c : Cut) := c.pc = stop ∧ c.model.regs.get 10 = .lit 0

private theorem halt {stop exit : PAddr} (ne : stop ≠ exit) (noneAt : program.lookup stop = none)
    (c : Cut) (h : missing stop c) : c.pc ≠ exit ∧ program.lookup c.pc = none :=
  h.1.symm ▸ And.intro ne noneAt

section
local instance : Stack.Window := .whole

elab "root_nop_arguments%" : term =>
  proposeCuts (scanMask long) (Reloc.Args.data image long) (Reloc.Args.start long) argsStop

private def proposed : List (Nat × Cut) := root_nop_arguments%

elab "root_parts%" : term => do
  let some xs := Rejected.splitLast (Reloc.Args.data image long) (Reloc.Args.start long) proposed 11
    | throwError "expected a root child test before the final return"
  return toExpr xs

def parts : List (Nat × Cut) := root_parts%

theorem route : Rejected.checked (Reloc.Args.data image long) M0.Args.returnPC
    (missing argsStop) (Reloc.Args.start long) parts := by
  repeat' refine Rejected.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem rejected : ¬ BootFile long := by
  intro file
  have read : Runtime.discover long = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by kernel_rfl
  obtain ⟨c⟩ := file _ read (by decide)
  obtain ⟨t,run,final⟩ := c.chosen
  exact (route.result (halt (by decide +kernel) (by kernel_rfl))).2 _ _ run final.1

private theorem branch [platform : Board] {pa : PAddr} {fw : Nat}
    (i : Input machine long pa fw) {allowHigh : Bool}
    (geom : Geometry.Suitable i.config allowHigh) (ok : i.tailOK image = true)
    (mapped : pa.toNat + long.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart image) (parts.map Prod.fst).sum =
      some (argsStop,t) ∧ t.regs.get 10 = 0 := by
  obtain ⟨c,run,pc,a0⟩ := (route.result (halt (by decide +kernel) (by kernel_rfl))).1
  obtain ⟨e,u,path,_,_⟩ := Reloc.Args.runTo i geom ok mapped run
  rw [pc] at path
  exact ⟨_,path,by simp only [Model.atFrame,Regs.eval_get,a0,Value.eval]⟩

end

section
local instance : Stack.Window := .deep

elab "root_nop_initrd%" : term =>
  proposeCuts (scanMask long) (Reserve.initData image long) Reserve.initStart initrdStop

def initParts : List (Nat × Cut) := root_nop_initrd%

theorem initRoute : Rejected.checked (Reserve.initData image long) Geometry.CollectEnd.pc
    (missing initrdStop) Reserve.initStart initParts := by
  repeat' refine Rejected.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem noReservationTrace (n k : Nat) : ¬ Reserve.Verified image long n k := by
  rintro ⟨_,_,c,run,ok⟩
  apply (initRoute.result (halt (by decide +kernel) (by kernel_rfl))).2 _ _ run
  simp only [Reserve.noInitrd,Reserve.answer,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1

end

namespace Failure
open M0.Early

-- Use the build-specific core crate name already attached to unwrap_failed.
-- Check the proposed names and the code against the original ELF below.
elab "diagnostic_symbol% " name:str : term => do
  let some src := KA.initBindings.find? (·.addr == KA.unwrapFailed)
    | throwError "Missing core::option binding"
  let full := src.name.replace "13unwrap_failed" name.getString
  let some (i,a) := image.file.symbols?.bind (·.resolve full)
    | throwError "Missing or ambiguous diagnostic symbol"
  return mkApp3 (mkConst ``Binary.Binding.mk) (toExpr full) (toExpr i) (toExpr a)

def expect := diagnostic_symbol% "13expect_failed"
def unwrap := diagnostic_symbol% "13unwrap_failed"

private def argsEnd := rv_pc% KA.chosen [54]
private def initrdEnd := rv_pc% KA.initramfs [96]

elab "diagnostic_bytes%" : term => do
  let xs ← [(argsStop,argsEnd),(initrdStop,initrdEnd)].mapM fun (a,b) => do
    let n := b.toNat - a.toNat
    let bs := Binary.readLE (fun p => (image.boot.byte p).toNat) (Mapped.phys a).toNat n
    pure (mkApp3 (mkConst ``Binary.Slice.mk) (toExpr a.toNat) (toExpr n) (toExpr bs))
  return ← Meta.mkListLit (mkConst ``Binary.Slice) xs

private def text : Binary.Snapshot := diagnostic_bytes%
def argsCode := rv_sites% text [argsStop,argsEnd]
def initrdCode := rv_sites% text [initrdStop,initrdEnd]

def argumentText := rv_addr% text [argsStop,rv_pc% KA.chosen [49]]

def entry (rd : Bool) := if rd then initrdStop else argsStop
def sites (rd : Bool) := if rd then initrdCode else argsCode
def callee (rd : Bool) := if rd then unwrap.addr else expect.addr

theorem linked : image.checkSymbols [expect,unwrap] = true ∧
    unwrap.addr = KA.unwrapFailed ∧
    expect.name.endsWith "4core6option13expect_failed" = true ∧
    unwrap.name.endsWith "4core6option13unwrap_failed" = true ∧
    argsCode.length = 7 ∧ initrdCode.length = 4 := by decide +kernel

theorem checked (rd : Bool) : Mapped.codeOK image (code (sites rd)) = true ∧
    image.codeLayout (code (sites rd)) = true := by cases rd <;> decide +kernel

theorem atCall (rd : Bool) (s : State) (ram : RamBank) :
    let u := Early.finish (entry rd) s (sites rd)
    Early.run (entry rd) s (sites rd) ram = some (callee rd,u) ∧ u.mem = s.mem ∧
    (rd = false → u.regs.get 11 = 19 ∧ u.regs.get 10 = argumentText) := by
  cases rd
  · exact ⟨by kernel_rfl,by kernel_rfl,fun _ => ⟨by kernel_rfl,by kernel_rfl⟩⟩
  · exact ⟨by kernel_rfl,by kernel_rfl,by simp⟩

theorem message :
    (List.range 19).map (fun i => (image.boot.byte ((Mapped.phys argumentText).toNat + i)).toNat) =
      "/chosen is required".toList.map Char.toNat := by kernel_rfl

theorem toHandler [Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (rd : Bool) (cpu : CPU) (cfg : MConf)
    (valid : Mapped.Config (GF := GF) cfg) (s : State) :
    Mapped.path (GF := GF) cpu cfg (entry rd) (s.own cpu) (code (sites rd)) (callee rd)
      ((Early.finish (entry rd) s (sites rd)).own cpu) :=
  Early.run_pathIn (bank := machine.ram) ⟨Nat.le_refl _,Nat.le_refl _⟩ cpu cfg valid _ _ _ _ _
    (atCall rd s machine.ram).1

end Failure

theorem reaches [platform : Board] {pa : PAddr} {fw : Nat}
    (i : Input machine long pa fw) {allowHigh : Bool}
    (geom : Geometry.Suitable i.config allowHigh) (ok : i.tailOK image = true)
    (mapped : pa.toNat + long.size ≤ 2^39) :
    ∃ t u, program.run i.config.ram KA.nodeFind (i.commonStart image) (parts.map Prod.fst).sum =
      some (argsStop,t) ∧ t.regs.get 10 = 0 ∧
      Early.run argsStop t Failure.argsCode i.config.ram = some (Failure.expect.addr,u) ∧
      u.mem = t.mem ∧ u.regs.get 11 = 19 ∧ u.regs.get 10 = Failure.argumentText := by
  obtain ⟨t,run,zero⟩ := branch i geom ok mapped
  obtain ⟨call,mem,params⟩ := Failure.atCall false t i.config.ram
  exact ⟨_,_,run,zero,call,mem,params rfl⟩

/-- Instantiate the separate initrd query's final symbolic cut. The actual
boot-argument failure above prevents a normal handoff to that query. -/
theorem initrdCall :
    ∃ c, @Cut.advance Stack.Window.deep (Reserve.initData image long) Reserve.initStart
        (initParts.map Prod.fst).sum = some c ∧ missing initrdStop c ∧
      ∀ (ram : RamBank) (e : Reloc.Env) (st : Early.Bytes) (frame : Early.Bytes → Early.Memory),
        let t := c.model.atFrame e st frame
        t.regs.get 10 = 0 ∧
        ∃ u, Early.run c.pc t Failure.initrdCode ram = some (Failure.unwrap.addr,u) ∧ u.mem = t.mem := by
  letI : Stack.Window := .deep
  obtain ⟨c,trace,last⟩ := (initRoute.result (halt (by decide +kernel) (by kernel_rfl))).1
  refine ⟨_,trace,last,?_⟩
  intro ram e st frame
  obtain ⟨call,mem,_⟩ := Failure.atCall true (c.model.atFrame e st frame) ram
  rw [last.1]
  exact ⟨by simp only [Model.atFrame,Regs.eval_get,last.2,Value.eval],_,call,mem⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``rejected,``reaches,``noReservationTrace,``initrdCall,``Failure.linked,
      ``Failure.checked,``Failure.toHandler,``Failure.message] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.RejectedRootNop
