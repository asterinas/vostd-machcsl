import M0.Runtime.Kspace.Table.Boot.Linear.TailExit
import M0.Runtime.Kspace.Table.Boot.Linear.TailState
import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Link

/-! The first small leaf starts at a GiB boundary. At either page
size the next slot is one. The mapper keeps the guards and returns
the live iterator to the physical mapping loop. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}


def tailEnd (b : BootConfig) := offset (count b) + (tailPage b).word
def tailLeft (b : BootConfig) := left b (count b) - (tailPage b).word

theorem tailAdvance (base : Cursor.Range b.limit) :
    Forward.advanceAt (direct (offset (count b))) (tailPage b) = direct (tailEnd b) := by
  have align := aligned base (Nat.le_refl (count b))
  apply Install.advanceAlignedAt
  unfold tailPage
  split
  · change _ % 2^21 = 0
    omega
  · change _ % 4096 = 0
    omega

theorem tailIndex (base : Cursor.Range b.limit) :
    Forward.Inside.index (tailPage b) (direct (offset (count b))) = 1 := by
  have align := aligned base (Nat.le_refl (count b))
  rw [Forward.Inside.index,tailAdvance base,tailEnd,direct_add]
  apply BitVec.eq_of_toNat_eq
  unfold tailPage
  split
  · change (((direct (offset (count b)) + 2097152) >>> (21 : Nat)) &&& 511).toNat = 1
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add]
    rw [show (2097152 : PAddr).toNat = 2^21 by decide +kernel,
      show (511 : PAddr).toNat = 2^9-1 by decide]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  · change (((direct (offset (count b)) + 4096) >>> (12 : Nat)) &&& 511).toNat = 1
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add]
    rw [show (4096 : PAddr).toNat = 4096 by decide +kernel,
      show (511 : PAddr).toNat = 2^9-1 by decide]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

structure Moved (img : Image) (b : BootConfig) (s u z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ t v, Resumed img b s u t r a word ∧ AtMove img b s t v r a x word ∧
    Forward.Inside.Post v z (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
      (direct (offset (count b))) (tailPage b)

theorem Moved.state (out : Moved img b s u z r a x word) (p : Plan b) (cov : Descriptor.covered b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    TailState img b z.mem r a word := by
  obtain ⟨_,_,resumed,back,moved⟩ := out.trace
  have stock := resumed.state p cov entry small
  obtain ⟨_,spill,update⟩ := moved.edits
  exact ((stock.keep p back.writes (by decide +kernel)).keep p spill (by decide +kernel)).keep p
    update (by decide +kernel)

variable {j src : State} {pa : PAddr} {l : Page}

/-- move_forward restores the iterator registers saved by map. The
link register is returned explicitly by the inner epilogue. -/
theorem restoredSlots (tail : DirectMap.Tail.Post j v src.regs)
    (link : z.regs.get 1 = v.regs.get 1)
    (kept : ∀ k : BitVec 5, k ∉ [1,2,5,11,12,13,14,15,16,17] → z.regs.get k = v.regs.get k) :
    ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, z.regs.get k = src.regs.get k := by
  intro k hit
  by_cases one : k = 1
  · subst k
    exact link.trans tail.ra
  have safe : ∀ i ∈ DirectMap.Enter.slots.map Prod.fst, i ≠ 1 →
      i ∉ [1,2,5,11,12,13,14,15,16,17] := by decide +kernel
  exact (kept k (safe k hit one)).trans (tail.restored k hit)

theorem insideFields (tail : DirectMap.Tail.Post j v src.regs)
    (moved : Forward.Inside.Post v z (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
      (direct pa) l) (before : Walk.StackSpace v.mem) :
    (∀ k ∈ DirectMap.Enter.slots.map Prod.fst, z.regs.get k = src.regs.get k) ∧
    Walk.StackSpace z.mem := by
  have kept := restoredSlots (src := src) (z := z) tail moved.ra moved.keeps
  have space : Walk.StackSpace z.mem := by
    obtain ⟨_,save,update⟩ := moved.edits
    exact fun ok => update.has (save.has (before ok))
  exact ⟨kept,space⟩

theorem Moved.fields (out : Moved img b s u z r a x word) (base : Cursor.Range b.limit)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    PadIntegral.Read imageBank z.mem (Stack.addr cursorDepth + 48 + 80) 8 (direct (tailEnd b)) ∧
    Loop.Ready z cursorDepth (tailEnd b) (tailLeft b) ∧
    Loop.Range b.limit (tailEnd b) (tailLeft b) := by
  obtain ⟨_,_,_,back,moved⟩ := out.trace
  obtain ⟨src,⟨_,done⟩,req,_,tail,_⟩ := back.trace
  have range := req.range
  rw [req.following,req.size] at range
  have value := moved.value
  rw [tailAdvance base] at value
  refine ⟨value,?_,range⟩
  obtain ⟨kept,space⟩ := insideFields (src := src) tail moved back.space
  obtain ⟨_,_,post⟩ := done.trace
  rw [Loop.Post,ite_eq_right (mt (left_eq_zero_iff b).mp rest)] at post
  obtain ⟨_,ready,_,_,sent⟩ := post
  rw [selectedTail base] at ready sent
  exact loopAfterPage kept space moved.stack ready sent

def moveRows := exitRows ++ Forward.insideRows

theorem moveInside [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (link : v.regs.get 1 = DirectMap.returnPC)
    (ready : Forward.ReadyAt v (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
      (direct pa) (tailPage b) (.large .third))
    (inside : Forward.Inside.index (tailPage b) (direct pa) ≠ 0) :
    ∃ z, Binary.path phys K cpu cfg KA.moveForward (v.own cpu)
      Forward.insideRows DirectMap.returnPC (z.own cpu) ∧
        Forward.Inside.Post v z (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
          (direct pa) (tailPage b) := by
  have lower : bcond .BGEU (tailPage b).tag Cursor.Dfs.Start.Depth.third.tag = false := by
    unfold tailPage
    split <;> decide +kernel
  obtain ⟨z,path,out⟩ := Forward.Inside.run cpu hc image access ⟨ready,lower,inside⟩
  rw [link,show jumpPc DirectMap.returnPC = DirectMap.returnPC by decide +kernel] at path
  exact ⟨z,path,out⟩

theorem moveTail [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (cov : Descriptor.covered b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (resumed : Resumed img b s u t r a word) :
    ∃ z, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) moveRows DirectMap.returnPC
      (z.own cpu) ∧ Moved img b s u z r a x word := by
  obtain ⟨v,path,back⟩ := exitTail cpu hc image access p cov entry small rest resumed
  obtain ⟨_,_,req,_,tail,_⟩ := back.trace
  obtain ⟨z,last,moved⟩ := moveInside (b := b) cpu hc image access (tail.ra.trans req.ra)
    back.ready (by rw [tailIndex (Cursor.Range.ofPlan p cov)]; decide +kernel)
  exact ⟨z,path.append last,t,v,resumed,back,moved⟩

end M0.Runtime.Kspace.Table.Boot.Linear
