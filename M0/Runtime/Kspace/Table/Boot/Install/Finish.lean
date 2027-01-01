import M0.Runtime.Kspace.Table.Boot.Install.Restore
import M0.Runtime.Kspace.Table.DirectMap.Tail
import M0.Runtime.Kspace.Table.DirectMap.Forward

/-! Return from a vacant insertion and advance the same-level cursor.
The hardware computes the next boundary by masking the old position.
For an aligned request this is exactly one page past the current address. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {src pre s t u v j z : State}
    {a pa word limit : PAddr} {i : Nat} {n : BitVec 16}

def finishRows := (returnRows ++ Tail.rows) ++ Forward.rows

def Finished (b : BootConfig) (src s t z : State) (a pa : PAddr) (i : Nat) : Prop :=
  ∃ j v, Returned b s t j a pa i ∧ Tail.Post j v src.regs ∧
    Forward.Post v z (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth) (direct pa) .third

theorem forwardReady
    (obj : Cursor.New.Return.Object v.mem a limit cursorDepth (Stack.addr cursorDepth + 48) (direct pa))
    (space : Walk.StackSpace v.mem) (sp : v.regs.get 2 = Stack.addr cursorDepth)
    (ra : v.regs.get 1 = DirectMap.returnPC) (base : v.regs.get 10 = Stack.addr cursorDepth + 48)
    (small : Cursor.wide limit = false) :
    Forward.Ready v (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth) (direct pa) .third ∧
    jumpPc (v.regs.get 1) = DirectMap.returnPC := by
  have lvl : Cursor.Lock.byteLevel limit = Depth.third.level := by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]
    rfl
  refine ⟨⟨sp,base,by decide +kernel,space (by decide +kernel),?_,?_,obj.start,
    by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
  · rw [DirectMap.Page.level,←lvl]; exact obj.level
  · rw [DirectMap.Page.level,←lvl]; exact obj.current
  rw [ra]
  decide +kernel

theorem Finished.fields (h : Finished b src s t z a pa i) (ra : src.regs.get 1 = DirectMap.returnPC) :
    PadIntegral.Read imageBank z.mem (Stack.addr cursorDepth + 48 + 80) 8
      (Forward.advance (direct pa) .third) ∧
    z.regs.get 2 = Stack.addr cursorDepth ∧ z.regs.get 1 = DirectMap.returnPC ∧
    (∀ k ∈ DirectMap.Enter.slots.map Prod.fst, z.regs.get k = src.regs.get k) ∧
    Walk.StackSpace z.mem := by
  obtain ⟨_,v,⟨_,_,_,_,_,out⟩,tail,moved⟩ := h
  refine ⟨moved.value,moved.stack,moved.ra.trans (tail.ra.trans ra),?_,?_⟩
  · intro k hit
    by_cases one : k = 1
    · subst k; exact moved.ra.trans tail.ra
    have safe : ∀ r ∈ DirectMap.Enter.slots.map Prod.fst, r ≠ 1 →
        r ∉ [1,2,11,12,13,14,15,16] := by decide +kernel
    exact (moved.keeps k (safe k hit one)).trans (tail.restored k hit)
  obtain ⟨_,first,second⟩ := moved.edits
  have available : Walk.StackSpace v.mem := by rw [tail.mem]; exact out.space
  intro q ok
  exact second.has (first.has (available ok))

theorem advanceVA {va : PAddr} {l : Page} (align : va.toNat % l.width = 0) :
    Forward.advanceAt va l = va + l.word := by
  have low : va &&& (l.word + (-1)) = 0 := by
    rw [BitVec.and_comm]
    exact BitVec.eq_of_toNat_eq ((l.low _).trans align)
  have eq := BitVec.and_or_distrib_left (x := va) (y := l.word + (-1)) (z := 0 - l.word)
  rw [show (l.word + (-1)) ||| (0 - l.word) = BitVec.allOnes 64 from by
        cases l with
        | base => decide +kernel
        | large d => cases d <;> decide +kernel,BitVec.and_allOnes,low,
      show (0 : PAddr) = 0#64 by rfl,BitVec.zero_or] at eq
  change va = va &&& (0 - l.word) at eq
  rw [Forward.advanceAt,←eq,BitVec.add_comm]

theorem advanceAlignedAt {l : Page} (align : (direct pa).toNat % l.width = 0) :
    Forward.advanceAt (direct pa) l = direct (pa + l.word) := by
  rw [advanceVA align,direct_add]

theorem advanceAligned {l : Depth} (align : (direct pa).toNat % l.width = 0) :
    Forward.advance (direct pa) l = direct (pa + l.word) :=
  advanceAlignedAt (l := .large l) align

theorem Finished.aligned (h : Finished b src s t z a pa i)
    (align : (direct pa).toNat % 2^30 = 0) :
    PadIntegral.Read imageBank z.mem (Stack.addr cursorDepth + 48 + 80) 8 (direct (pa + 2^30)) := by
  obtain ⟨_,_,_,_,moved⟩ := h
  have value : PadIntegral.Read imageBank z.mem (Stack.addr cursorDepth + 48 + 80) 8
      (Forward.advance (direct pa) .third) := moved.value
  rw [advanceAligned (l := .third) align] at value
  exact value

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem finish (p : Plan b) (frame : Slot.Frame b a) (post : Post b s t a pa word i n)
    (enter : DirectMap.Enter.Post src u a cursorDepth b.limit pa) (before : s.mem = u.mem)
    (stack : src.regs.get 2 = Stack.addr cursorDepth) (ra : src.regs.get 1 = DirectMap.returnPC)
    (small : Cursor.wide b.limit = false)
    (branch : Branch.PostAt pre s false (DirectMap.Enter.sp cursorDepth)
      (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth + 208)) :
    ∃ z, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) finishRows
      DirectMap.returnPC (z.own cpu) ∧ Finished b src s t z a pa i := by
  have link : jumpPc (s.regs.get 1) = Branch.replaceReturn := by
    rw [branch.ra]; decide +kernel
  obtain ⟨j,back,returned⟩ := returns cpu hc image access p frame post branch.stack link
  obtain ⟨_,_,_,_,restored,out⟩ := id returned
  have saved := post.savedAfterReturn p frame restored out enter before
  have ready : Tail.Ready j src.regs cursorDepth :=
    ⟨by decide +kernel,out.stack,stack,saved,out.result⟩
  obtain ⟨v,path,tail⟩ := Tail.run cpu hc image access ready
  have obj := post.objectAfterReturn p frame restored out enter before
  have space : Walk.StackSpace v.mem := by rw [tail.mem]; exact out.space
  rw [← tail.mem] at obj
  have base : v.regs.get 10 = Stack.addr cursorDepth + 48 := by
    rw [tail.cursor,out.regs]
    exact branch.savedCursor
  obtain ⟨forward,exit⟩ := forwardReady obj space (tail.stack.trans stack) (tail.ra.trans ra) base small
  obtain ⟨z,last,moved⟩ := Forward.run cpu hc image access forward
  rw [exit] at last
  exact ⟨z,(back.append path).append last,j,v,returned,tail,moved⟩

end M0.Runtime.Kspace.Table.Boot.Install
