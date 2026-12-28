import M0.Runtime.Metadata.Borrow.Writeback.Spec

namespace M0.Runtime.Metadata.Borrow.Writeback
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

private theorem edge : ∀ x ∈ Early.code Unwind.edgeSites, x ∈ Unwind.rows ++ Skip.rows := by
  unfold Unwind.edgeSites Unwind.rows Skip.rows Early.code
  rw [List.map_append]
  intro x hx
  apply List.mem_append.mpr
  refine (List.mem_append.mp hx).imp_right ?_
  intro mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨a,List.mem_of_mem_drop ha,rfl⟩

private theorem combine (xs ys : List Site) :
    Early.code (xs ++ ys) = Early.code xs ++ Early.code ys := List.map_append

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {cpu : CPU} {r s t : State}

omit [CurCtx] in
private theorem withinRows {K U P Q : IProp GF} {pc pf : PAddr} {xs : Switch.Code}
    (h : Binary.transition phys K U cpu cfg pc P xs pf Q)
    (sub : ∀ x ∈ xs, x ∈ allRows := by
      intro a ha
      simp only [allRows,Traversal.throughConversion,Traversal.rows,rows,combine,
        Skip.rows,Update.rows,Encode.rows,Finish.rows,List.mem_append] at ha ⊢
      have e : a ∈ Early.code Unwind.edgeSites → a ∈ Unwind.rows ∨ a ∈ Early.code Skip.sites :=
        fun m => List.mem_append.mp (edge a m)
      grind only) :
    Binary.transition phys K U cpu cfg pc P allRows pf Q :=
  Replay.Program.embedTransition h sub

variable [BootWindow]

/-- Fetch SD through the current high path, execute the write through
the linear path, then continue with the changed high path. -/
theorem mark (cpu : CPU) (hc : Config (GF := GF) cfg) (t : State) (p : Pointer.Marks)
    (k : Pointer.Slot) (address : t.regs.get 19 = k.va)
    (value : t.regs.get 10 = ptrWithRSW k.ppn 1) :
    Binary.transition phys (Pointer.hold cpu p) (Pointer.hold cpu (p.put k 1)) cpu cfg
      Update.returnPC (t.own (GF := GF) cpu) storeCode Unwind.jumpPC (t.own cpu) := by
  apply (Pointer.access cpu hc p).stepChange (i := storeRow) hc
    (Pointer.store cpu hc Update.returnPC Unwind.jumpPC t.regs (owns t.mem) p k 1 address value)
    (Binary.done cpu cfg Unwind.jumpPC (t.own cpu))
  exact ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩

/-- Return to the root frame using the updated high mapping. The same
code runs with the second token to finish the walk. -/
theorem fromStore (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (root : Root.Post r s) (atSD : Traversal.AtStore s t) :
    Binary.transition phys (T cpu) (Pointer.hold cpu Pointer.bothDone) cpu cfg
      Update.returnPC iprop(t.own (GF := GF) cpu ∗ lastEntry) allRows Root.returnPC
        iprop(∃ x : State, ⌜Post s x⌝ ∗ x.own cpu ∗ lastEntry) := by
  obtain ⟨u,child⟩ := Unwind.fromStore atSD
  obtain ⟨q,pop,back⟩ := Unwind.run child
  obtain ⟨w,pack,call⟩ := Unwind.rootCall root back
  obtain ⟨x,finish,done⟩ := Unwind.exitRoot call
  have first := Pointer.access cpu hc Pointer.childDone
  have second := Pointer.access cpu hc Pointer.bothDone
  have cursor : t.regs.get 19 = Pointer.Slot.child.va := by
    obtain ⟨_,_,enc⟩ := atSD
    rw [enc.cursor]
    decide +kernel
  have finalSlot := Skip.validWith cpu hc first bank child.check
  simp only [Binary.Contract.Valid,Skip.contract,ite_true,child.addr] at finalSlot
  intro img ok
  have sd1 := withinRows (mark cpu hc t Pointer.initial .child cursor
    (by rw [atSD.pointer.2.1]; decide +kernel)) |> (· img ok)
  have bump := withinRows (run_pathWith bank cpu cfg hc first _ _ _ _ _ child.step) |> (· img ok)
  have load := withinRows finalSlot |> (· img ok)
  have leave := withinRows (run_pathWith bank cpu cfg hc first _ _ _ _ _ pop) |> (· img ok)
  have encode := withinRows (run_pathWith bank cpu cfg hc first _ _ _ _ _ pack) |> (· img ok)
  have sd2 := withinRows (mark cpu hc w Pointer.childDone .root
    (by rw [call.cursor]; decide +kernel) (by rw [call.value]; decide +kernel)) |> (· img ok)
  have exit := withinRows (run_pathWith bank cpu cfg hc second _ _ _ _ _ finish) |> (· img ok)
  simp only [Pointer.bothDone,Pointer.childDone,Unwind.atExit,lastEntry] at sd1 bump load leave encode sd2 exit ⊢
  unfold Binary.resumeAt at sd1 bump load leave encode sd2 exit ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,⟨Ht,Hlast⟩,HΦ⟩
  icases Pointer.start cpu $$ HT with HT
  iapply sd1
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply bump
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply load
  iframe Hw Hc Hclk Hp HT Ht Hlast
  iintro Hc Hclk Hp HT ⟨Ht,Hlast⟩
  iapply leave
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply encode
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply sd2
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply exit
  iframe Hw Hc Hclk Hp HT Ht
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists x
  iframe Ht Hlast
  ipureintro
  exact ⟨⟨t,q,w,atSD,back,call,done⟩,done.stack,done.ret,done.saved,done.space⟩

end M0.Runtime.Metadata.Borrow.Writeback
