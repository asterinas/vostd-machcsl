import M0.Certificates.Family.Queries.FindNext.Memory.Spec

/-! The same memory call may encounter any number of skipped siblings.
The machine must return the exact tuple selected by the file decoder. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Memory
open MachCSL M0.Early Success

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

local instance memoryProof : Stack.Window := .whole

variable {img : Image} {dt : File} {j : Nat} {p : Pattern.Params}
  {s : Path} {r : Regs} {t u : Model}

private theorem answer (ok : Discover.Answer dt t) (gp : r.get 3 = .reg 3)
    (ext : Extends (Substitution.model r t) u) : Discover.Answer dt u := by
  obtain ⟨live,global,ptr,len,address,size⟩ := ok
  refine ⟨List.all_eq_true.mpr ?_,(ext.get global).trans gp,
    transferredWord (by decide) ext ptr,transferredWord (by decide) ext len,
    transferredWord (by decide) ext address,transferredWord (by decide) ext size⟩
  intro z mem
  have h := List.all_eq_true.mp live z mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,ext.get h.2⟩

theorem Path.trace {body fields : Nat}
    (before : Origin site img dt (scanMask dt) (Opening.limit dt) body fields j)
    (code : s.checked = true) (ok : s.accepts img dt p body fields j = true) :
    ∃ n, Family.discover img dt n = true := by
  obtain ⟨observed,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pc,result⟩ := of_decide_eq_true done
  have separated : Separate start.cells := by simp [Separate,start,Cut.freeze,Discover.start]
  obtain ⟨n,q,_,path,exit,gp,larger⟩ :=
    s.toCall.execute (start:=start) (policy img dt) (space img dt) before separated (by kernel_rfl)
      code observed
  have low : ∀ x ∈ start.cells, x.pos+x.width ≤ Stack.Window.deep.size := by
    intro x h
    change x ∈ [Cell.mk 0x6c48 8 (.reg 1)] at h
    obtain rfl := List.mem_singleton.mp h
    decide +kernel
  refine ⟨n,memoryTrace.checked ?_⟩
  exact @traceOf Stack.Window.deep _ _ _ _ _ _ (toDeep deepWrites low path) ⟨exit.trans pc,answer result gp larger⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Memory
