import M0.Runtime.Metadata.Borrow.Encode.Proof

/-! Instantiate the page-table variant of PteScalar at a caller-provided
stack offset. The walker updates existing pointers at SP+8 and the mapper
creates fresh ones at SP+104. The PTE store follows this call. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open FrameMeta (metaSP)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

variable {s z t : State} {pa : PAddr} {flags : BitVec 8}

/-- The software marker occupies RSW bit 8. The existing child PPN
and pointer flags are unchanged by this encoding. -/
theorem firmwarePointer :
    encoded KA.bootL2 0x40 = kPtr KA.l2PPN ||| 0x100 ∧
    encoded KA.bootL2 0x40 = 0x20081101 := by decide +kernel

def Frame (sp : PAddr) (off : PAddr := 8) :=
  let top := sp + (-16)
  let save := top + 8
  let stack : Span := ⟨initStackPA,initStackSize,fun _ => 0⟩
  legal top 8 imageBank = true ∧ legal save 8 imageBank = true ∧
  stack.covers (physical top) 8 = true ∧ stack.covers (physical save) 8 = true ∧
  (physical save).toNat = (physical top).toNat + 8 ∧
  apart (physical save) 8 (physical (sp+off)) 1 ∧
  apart (physical save) 8 (physical (sp+off+1)) 1 ∧
  apart (physical save) 8 (physical (sp+off+8)) 8

theorem readyAt {sp off : PAddr}
    (tag : PadIntegral.Read imageBank z.mem (z.regs.get 10) 1 1)
    (attrs : PadIntegral.Read imageBank z.mem (z.regs.get 10+1) 1 flags)
    (page : PadIntegral.Read imageBank z.mem (z.regs.get 10+8) 8 pa)
    (base : z.regs.get 10 = z.regs.get 2 + off)
    (space : Walk.StackSpace z.mem) (ptr : z.regs.get 2 = sp)
    (ok : guardMask &&& pa = 0 := by decide +kernel)
    (frame : Frame sp off := by
      unfold M0.Runtime.Metadata.Borrow.Encode.Frame; dsimp only; decide +kernel) :
    Ready z pa flags := by
  obtain ⟨lo,hi,x,y,adj,a,b,c⟩ := frame
  refine ⟨tag,attrs,page,ok,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [slot,link,savedRA,localSP,base,ptr]
  · exact lo
  · exact hi
  · exact space x
  · exact space y
  · exact adj
  · exact a
  · exact b
  exact c

theorem ready (args : Update.Args z) (space : Walk.StackSpace z.mem)
    (ptr : z.regs.get 2 = metaSP + (-224) + (-96) + (-96)) : Ready z KA.bootL2 0x40 :=
  readyAt args.tag args.flags args.child args.ptr space ptr

theorem postOfUpdate (args : Update.Args z) (space : Walk.StackSpace z.mem)
    (run : Result z t KA.bootL2 0x40) : Post z t :=
  ⟨run,run.out.trans firmwarePointer.2,
    (run.keep 19 (by decide) (by decide) (by decide)).trans args.cursor,
    run.ra.trans args.ret,fun hit => run.writes.has (space hit)⟩

theorem Post.pte (post : Post z t) : t.regs.get 10 = kPtr KA.l2PPN ||| 0x100 :=
  post.out.trans firmwarePointer.1

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready s pa flags) :
    (contract (GF := GF) cpu s pa flags).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromUpdate (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (args : Update.Args z) (space : Walk.StackSpace z.mem)
    (ptr : z.regs.get 2 = metaSP + (-224) + (-96) + (-96)) :
    path (GF := GF) cpu cfg Update.fromReprPC (z.own cpu) rows Update.returnPC
      iprop(∃ t : State, ⌜Post z t⌝ ∗ t.own cpu) := by
  have path := valid cpu hc bank (ready args space ptr)
  have target : jumpPc (z.regs.get 1) = Update.returnPC := by rw [args.ret]; decide +kernel
  simp only [Binary.Contract.Valid,contract,target] at path
  apply Binary.path.consequence path .rfl
  iintro ⟨%t,%result,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact postOfUpdate args space result

end M0.Runtime.Metadata.Borrow.Encode
