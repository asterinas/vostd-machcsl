import M0.Certificates.Family.Queries.FindNext.Cpus.Spec

/-! Restore the CPU iterator's stack words after an arbitrary number
of earlier subtrees. The symbolic scratch stack is not assumed empty
upon return. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
open MachCSL M0.Early Allocation.Processors Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

variable {img : Image} {dt : File} {j parent pos : Nat} {p : Pattern.Params}
  {s : Path} {r : Regs} {t u : Model}

private theorem answer (ok : Enter.Answer dt parent pos t) (gp : r.get 3 = .reg 3)
    (ext : Extends (Substitution.model r t) u) : Enter.Answer dt parent pos u := by
  obtain ⟨stack,global,src,ptr,len,descriptor,outer,left,flag⟩ := ok
  exact ⟨ext.get stack,(ext.get global).trans gp,ext.get src,
    transferredWord (by decide) ext ptr,transferredWord (by decide) ext len,transferredWord (by decide) ext descriptor,
    transferredWord (by decide) ext outer,transferredWord (by decide) ext left,transferredWord (by decide) ext flag⟩

theorem Path.trace {body fields : Nat}
    (before : Origin site img dt (scanMask dt) (Opening.limit dt) body fields j)
    (code : s.checked = true) (ok : s.accepts img dt p body fields j parent pos = true) :
    ∃ n, ∀ xs, Family.enter img dt ⟨n,⟨parent,pos,xs⟩⟩ = true := by
  obtain ⟨observed,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pc,result⟩ := of_decide_eq_true done
  obtain ⟨n,q,_,path,exit,gp,larger⟩ :=
    s.toCall.execute (start:=start) (policy img dt) (space img dt) before List.Pairwise.nil (by kernel_rfl)
      code observed
  refine ⟨n,fun xs => enterTrace.checked ?_⟩
  exact traceOf path ⟨exit.trans pc,answer result gp larger⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus
