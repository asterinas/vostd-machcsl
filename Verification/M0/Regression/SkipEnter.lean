import Verification.M0.Regression.RelocatedSuffix
import M0.Certificates.Family.Queries.SkipEnter.Link
import M0.Certificates.Family.Queries.SkipEnter.Function.Link

/-! The first descent into bus in the longer tree. The prefix stops at
the parent child test. The name and its length come from the DTB. -/
namespace M0.SkipEnterCheck
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks Family.Queries
open M0.Artifact (image)
open M0.RelocatedSuffix (long)
local instance : Stack.Window := .whole
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def data := Reloc.Args.data image long
def cur : PAddr := KA.sp-0x31b0
def sp : PAddr := KA.sp-0x3530

elab "skip_enter_sample%" : term => do
  let some q := Cut.advance data (Reloc.Args.start long) 759 | throwError "expected first child"
  return toExpr q

def sample : Cut := skip_enter_sample%

theorem tag : SkipTail.Word long (scanMask long) 232 1 := by
  refine ⟨by decide +kernel,by kernel_rfl,?_⟩
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl <;> decide +kernel

theorem name : SkipEnter.Name long (scanMask long) (232+4) 992 (Fdt.ascii "bus") := by
  refine ⟨by decide +kernel,by decide,by kernel_rfl,?_⟩
  intro k lo hi
  change k < 240 at hi
  rcases show k = 236 ∨ k = 237 ∨ k = 238 ∨ k = 239 by omega with rfl|rfl|rfl|rfl <;> decide +kernel

theorem parent : SkipEnter.Parent sample.model (sp+80) cur (.lit KA.deviceTree) := by
  constructor <;> kernel_rfl

theorem ready : SkipEnter.StackReady data (sp+80) cur 2 := by
  have h := SkipEnter.argsReady (top := 0xcb20) (point := 0xce50) (depth := 2) image long
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show Stack.addr 0xcb20 = sp+80 by decide +kernel,show Stack.addr 0xce50 = cur by decide +kernel] at h
  exact h

theorem rootFrame : SkipTail.Frame data (sp+80) cur := ready.frame
theorem rootOrder : SkipEnter.Order (sp+80) := ready.order
theorem rootLayout : SkipReturn.Layout (sp+80) cur := ready.layout
theorem space : SkipReturn.Space data (sp+80) cur 2 := ready.space

private theorem layer : SkipReturn.Layer data (sp+80) cur := space.1
private theorem lower : SkipReturn.lower (sp+80) = sp := by decide +kernel

theorem frame : SkipEnter.Frame data sp := lower ▸ layer.frame
theorem order : SkipEnter.Order sp := lower ▸ layer.order
theorem layout : SkipReturn.Layout sp cur := lower ▸ layer.layout

theorem pos : SkipEnter.Position sample.model.cells cur 232 (992+4) := by
  constructor <;> constructor <;> kernel_rfl

theorem entry : Cut.advance data (Reloc.Args.start long) 759 = some sample := by
  kernel_rfl

theorem bus : ∃ q, Cut.advance data (Reloc.Args.start long) 774 = some q ∧ q.pc = KA.fromUtf8 ∧
    SkipEnter.Utf8 q.model sp cur (.lit KA.deviceTree) 236 992 3 ∧
    SkipReturn.Saved q.model.cells sp (SkipReturn.parent cur (.lit KA.deviceTree)) :=
  SkipEnter.append entry (by kernel_rfl) ⟨rfl,rfl,by decide +kernel⟩ tag name parent frame order layout pos

/-! Insert a property-free device at the suffix boundary. Its twenty-byte
name starts four bytes past an aligned address. This exercises four byte
loads followed by one 16-byte load pair and an exact end, without a tail.
The caller is supplied directly at the function ABI boundary. -/
namespace Wide
open M0.Regression (nodeBytes fileExpr)

elab "skip_enter_wide%" : term => do
  let some dt := StructureSuffix.insert StructureSuffix.target
      (nodeBytes "serial-extended@3000" ByteArray.empty)
    | throwError "No resource suffix"
  return fileExpr dt

def dt : File := skip_enter_wide%
def mem := Reloc.Args.data image dt
def endPos := Fdt.word dt 8 + Fdt.word dt 36
def returnAt := rv_pc% KA.nodeFind [236]
def call : Model :=
  let r := ((Regs.init.set 1 (.lit returnAt)).set 2 (.lit (sp+80))).set 10 (.lit cur)
  ⟨r,SkipTail.saved [] cur 1024 (SkipTail.addr (endPos-1024))⟩

theorem resources : Runtime.discover dt = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by
  kernel_rfl

private theorem shape : ∃ key, SkipEnter.Function.Tree dt (scanMask dt) endPos 1024 1052 0 key :=
  SkipEnter.Function.Tree.ofBytes (by decide +kernel) (by kernel_rfl)

private theorem args : SkipEnter.Function.Input call sp cur returnAt 1024 endPos := by
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  constructor <;> constructor <;> kernel_rfl

theorem returned : ∃ n t, Family.run (scanMask dt) mem KA.skipNode call n =
    some (jumpPc returnAt,t) ∧ SkipEnter.Function.Result call t sp cur returnAt endPos 1052 := by
  have h := SkipEnter.argsReady (top := 0xcb20) (point := 0xce50) (depth := 1) image dt
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have cap := SkipEnter.Function.Capacity.child h
  rw [show SkipReturn.lower (Stack.addr 0xcb20) = sp by decide +kernel,
    show Stack.addr 0xce50 = cur by decide +kernel] at cap
  obtain ⟨_,node⟩ := shape
  exact SkipEnter.Function.run (dt := dt) (d := mem) ⟨rfl,rfl,by decide +kernel⟩ (by unfold SkipReturn.MaskLiteral;kernel_rfl)
    (by decide +kernel) (by decide +kernel) cap args node

end Wide

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``bus,``ready,``SkipEnter.empty,``SkipEnter.padding,``SkipEnter.query,
      ``Wide.resources,``Wide.returned,``SkipEnter.Function.query] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.SkipEnterCheck
