import M0.Certificates.Family.Queries.SkipReturn.Search.Link
import M0.Certificates.Family.Queries.SkipEnter.Stack.Root

/-! Propose a structural segment at a live child test. The generator reads
the first cut, the file and the load mask. Its checker verifies the
original cut and all structural, stack and load conditions in Lean. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance : Stack.Window := .whole

structure Segment where
  top : Nat
  point : Nat
  caller : Value
  saved : Caller
  first : Bool
  start : Nat
  limit : Nat
  stop : Nat
  depth : Nat

private def literal (r : Regs) (i : BitVec 5) := (r.get i).literal

/-- Proposal only. In particular an unexpected caller register or
missing slot cannot produce a certificate by itself. -/
def propose (dt : File) (entry : Cut) : Option Segment := do
  let s := entry.model
  let sp ← literal s.regs 2
  let cur ← literal s.regs 8
  let len ← literal s.regs 10
  let some (.ptr pos) := lookup (offset (cur+0)) 8 s.cells | none
  let j := pos.toNat
  let limit := j+len.toNat
  let (stop,depth) ← Forest.decode dt (scanMask dt) limit j
  let slot := fun k : PAddr => lookup (offset (sp+k)) 8 s.cells
  let ra ← (← slot 72).literal
  let caller : Caller := ⟨ra,← slot 64,← slot 56,← slot 48,← slot 40⟩
  return ⟨offset sp,offset cur,s.regs.get 9,caller,entry.pc == SkipEnter.inspect,j,limit,stop,depth⟩

structure Checked (img : Image) (dt : File) (entry : Cut) (p : Segment) : Prop where
  pc : entry.pc = dispatch p.first
  ro : MaskLiteral (Reloc.Args.data img dt)
  size : p.limit ≤ dt.size
  small : dt.size < 2^64
  signed : p.limit < 2^63
  forest : Forest dt (scanMask dt) p.limit p.start p.stop p.depth
  stack : SkipEnter.StackReady (Reloc.Args.data img dt) (Stack.addr p.top) (Stack.addr p.point) p.depth
  slots : Saved entry.model.cells (Stack.addr p.top) p.saved
  input : At entry.model (Stack.addr p.top) (Stack.addr p.point) p.caller p.start
    (p.limit-p.start) p.first

variable {img : Image} {dt : File} {entry : Cut} {p : Segment} {m : Nat}

/-- The generated certificate is composable using only the local
contract. No preliminary run through the recursive body is needed. -/
theorem Checked.append (proof : Checked img dt entry p)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some entry) :
    ∃ n t, Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) (m+n) = some t ∧
      t.pc = jumpPc p.saved.ra ∧
      Output t.model (Stack.addr p.top) (Stack.addr p.point) p.saved (p.stop+4) (p.limit-p.stop-4) ∧
      Protects entry.model.cells t.model.cells (Stack.addr p.top) (Stack.addr p.point) :=
  proof.forest.append ⟨rfl,rfl,proof.small⟩ proof.ro proof.size proof.signed pre proof.pc
    proof.stack.frame proof.stack.layout proof.stack.order proof.stack.space proof.slots proof.input

theorem Checked.search [Board] {pa out : PAddr} {fw : Nat} {high : Bool}
    (proof : Checked img dt entry p) (i : Runtime.Input machine dt pa fw)
    (geom : Geometry.Suitable i.config high) (ready : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some entry)
    (ctx : Search.Context (Reloc.Args.data img dt) entry.model.cells
      (Stack.addr p.top) (Stack.addr p.point) out p.saved)
    (room : p.stop+8 ≤ p.limit) (word : SkipTail.Word dt (scanMask dt) (p.stop+4) 1) :
    ∃ n r st, program.run i.config.ram KA.nodeFind (i.commonStart img) (m+n+5) =
        some (FindTail.descend,⟨r,Reloc.Args.memory i img st⟩) ∧
      Early.read st (offset out) 8 = 0 ∧
      Early.read st (offset (Stack.addr p.point + 8)) 8 = SkipTail.addr (p.limit-p.stop-4) :=
  Search.query proof.forest i geom ready mapped pre proof.pc proof.ro proof.size proof.small
    proof.signed proof.stack.frame proof.stack.layout proof.stack.order proof.stack.space
    proof.slots proof.input ctx room word

open Lean Elab Command

/-- Generate a checked forest at a cut in the argument-reader stack window. -/
elab "check_skip_forest " img:ident ", " dt:ident ", " entry:ident " as " name:ident : command => do
  let witness := mkIdent (name.getId.appendAfter "Segment")
  elabCommand (← `(def $witness : Segment := (propose $dt $entry).get (by kernel_rfl)))
  elabCommand (← `(theorem $name : Checked $img $dt $entry $witness := by
    refine ⟨by kernel_rfl,by unfold MaskLiteral; kernel_rfl,by decide +kernel,
      by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
    · exact Forest.ofBytes (by decide +kernel) (by kernel_rfl)
    · exact SkipEnter.argsReady _ _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · constructor <;> constructor <;> kernel_rfl
    refine ⟨?_,?_,by kernel_rfl,?_⟩
    · constructor <;> kernel_rfl
    · constructor <;> constructor <;> kernel_rfl
    intro later
    first
    | exact False.elim ((by decide +kernel : ($witness).first ≠ false) later)
    | exact ⟨by constructor <;> kernel_rfl,by kernel_rfl,by kernel_rfl⟩))

end M0.Runtime.Reloc.Family.Queries.SkipReturn
