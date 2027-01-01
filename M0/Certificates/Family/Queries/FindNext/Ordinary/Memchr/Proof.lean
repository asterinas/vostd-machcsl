import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Lead
import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Entry

/-! Both alignment paths through memchr_aligned meet the same return
contract for every name longer than the inlined search threshold. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


private def alignedCode := rv_sites% KA.snapshot [alignedPC,misaligned]

private theorem exactWord (h : Begin s r w j size) (long : 16 ≤ size) :
    ∃ t, Family.step mask d alignedPC s = some (start,t) ∧
      Bound t r w j size 0 ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 13 (.lit 0)
    let v := a.set 14 (.lit (addr (size-16)))
    have len : a.get 12 = .lit (addr size) := h.length
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,rfl⟩,rfl⟩,rfl⟩
    change Family.sites mask d alignedPC ⟨u,xs⟩ alignedCode = _
    unfold alignedCode
    rw [writeReg 13 (.simple (.addi 13 0 0)) (.lit 0) (by intros;rfl),
      writeReg (r:=a) 14 (.simple (.addi 14 12 0xff0)) (.lit (addr (size-16))) (by
        intros;rw [Regs.core,Regs.simple,len,Value.add,
          show addr size+(0xff0 : BitVec 12).signExtend 64 = addr (size-16) from cutoff long])]
    rfl

theorem run (h : Begin s r w j size) (text : Text mask d (j+4) size)
    (long : 16 ≤ size) (ro : Early.read d.ro (roOffset biasVA) 8 = bias) :
    Complete mask d w r j size KA.memchrAligned s := by
  obtain ⟨t,go,live,cs,rounded⟩ := align (mask:=mask) (d:=d) h
  have al := leading (addr (j+4))
  by_cases eq : leadBytes (addr (j+4)) = 0
  · rw [ite_eq_left eq] at go
    rw [eq] at al
    obtain ⟨u,init,bound,keep⟩ := exactWord (mask:=mask) (d:=d) live long
    exact ((startWide bound text long al rfl ro).step init keep).step go cs
  rw [ite_eq_right eq] at go
  have width : size < 2^64 := by have := text.inside;have := text.small;omega
  have short := shortLead (addr (j+4))
  obtain ⟨u,init,state,keep,ready⟩ := seedHead (mask:=mask) (d:=d) live rounded long width
  exact ((lead state text long (by omega) (by omega) al ro ready).path init keep).step go cs

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
